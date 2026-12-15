import RecursiveProcessCosmopsychism
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

universe u

namespace RecursiveProcessCosmopsychism.VolumeII

open RecursiveProcessCosmopsychism
open scoped BigOperators

/-! ### Non-Trivial Multi-State Witness (`Bool` with `true ≠ false`) -/

def nonTrivialManifold : BidirectionalManifold.{u} where
  State := fun _ => ULift Bool
  nonempty_state := fun _ => ⟨ULift.up true⟩
  precedes := fun _ s₁ s₂ => s₁.down = !s₂.down
  succeeds := fun _ s₁ s₂ => s₂.down = !s₁.down
  no_floor := fun _ s => ⟨ULift.up (!s.down), by simp⟩
  no_ceiling := fun _ s => ⟨ULift.up (!s.down), by simp⟩

def nonTrivialCategory : ObjectFreeCategory.{u} (ULift Bool) where
  src := fun b => b
  tgt := fun b => b
  comp := fun _ f _ => f
  src_idempotent := fun _ => rfl
  tgt_idempotent := fun _ => rfl
  src_tgt := fun _ => rfl
  tgt_src := fun _ => rfl
  comp_src := fun _ _ _ => rfl
  comp_tgt := fun _ _ h => h
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ _ _ => rfl

def nonTrivialEndofunctor : Endofunctor nonTrivialCategory.{u} where
  map := fun b => ULift.up (!b.down)
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl
  map_comp := fun _ _ _ => rfl

theorem nontrivial_model_inhabited :
    ∃ (e₁ e₂ : ULift.{u} Bool),
      IsIdentity nonTrivialCategory e₁ ∧
      IsIdentity nonTrivialCategory e₂ ∧
      e₁ ≠ e₂ ∧
      nonTrivialEndofunctor.map e₁ ≠ e₁ := by
  refine ⟨ULift.up true, ULift.up false, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    have := congrArg ULift.down h
    simp at this
  · intro h
    have := congrArg ULift.down h
    change (!true) = true at this
    simp at this

/-! ### Part I, Formal Model 8: Hyperset-Anchored AQFT Nets & Microcausality -/

def HypersetSub (U W : Hyperset.{u}) : Prop :=
  ∀ x : Hyperset.{u}, Hyperset.mem x U → Hyperset.mem x W

def HypersetDisjoint (U W : Hyperset.{u}) : Prop :=
  ∀ x : Hyperset.{u}, ¬(Hyperset.mem x U ∧ Hyperset.mem x W)

/-- Lifts any small APG in universe `u` to universe `u + 1` for registration inside `Omega.{u}`. -/
def liftAPG (G : APG.{u}) : APG.{u + 1} where
  Vertex := ULift.{u + 1} G.Vertex
  edge v₁ v₂ := G.edge v₁.down v₂.down
  root := ULift.up G.root

/-- Every localized cut `G : APG.{u}` is registered as an element of `Omega.{u}`. -/
theorem every_cut_registered_in_omega (G : APG.{u}) :
    Hyperset.mem (Quotient.mk apgSetoid (liftAPG G)) Omega.{u} := by
  change APGMem (liftAPG G) OmegaAPG.{u}
  refine ⟨some ⟨G, G.root⟩, trivial, ?_⟩
  refine ⟨fun v₁ v₂ => v₂ = some ⟨G, v₁.down⟩, rfl, ?_⟩
  intro x y hxy
  subst hxy
  constructor
  · intro x' hx'
    exact ⟨some ⟨G, x'.down⟩, ⟨rfl, hx'⟩, rfl⟩
  · intro y' hy'
    rcases y' with _ | ⟨G', v'⟩
    · exact False.elim hy'
    · rcases hy' with ⟨hG, hv'⟩
      subst hG
      exact ⟨ULift.up v', hv', rfl⟩

structure HypersetAQFTNet (Alg : Type u) where
  localAlg : Hyperset.{u} → Set Alg
  commute : Alg → Alg → Prop
  isotony : ∀ U W : Hyperset.{u}, HypersetSub U W → localAlg U ⊆ localAlg W
  microcausality : ∀ U W : Hyperset.{u}, HypersetDisjoint U W →
    ∀ a ∈ localAlg U, ∀ b ∈ localAlg W, commute a b

theorem decoupled_hypersets_no_signaling {Alg : Type u}
    (net : HypersetAQFTNet Alg) (U W : Hyperset.{u}) (hdisj : HypersetDisjoint U W) :
    ∀ a ∈ net.localAlg U, ∀ b ∈ net.localAlg W, net.commute a b :=
  net.microcausality U W hdisj

/-! ### Part II, Theorem 4: Permutation-Invariant Envariance & Born Rule -/

theorem cantor_enables_unbounded_subdivision (S : Type u) :
    Cardinal.mk S < Cardinal.mk (Set S) :=
  internal_cantor_gradient S

theorem envariant_phase_norm_sq (c : ℂ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * φ) * c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [mul_comm Complex.I (φ : ℂ), norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

structure EnvariantEnsemble (N : ℕ) where
  prob : Fin N → ℝ
  swap_invariant : ∀ (σ : Equiv.Perm (Fin N)) (i : Fin N), prob (σ i) = prob i
  normalized : ∑ i : Fin N, prob i = 1

theorem envariant_swap_forces_uniform {N : ℕ} (E : EnvariantEnsemble N)
    (hN : (N : ℝ) ≠ 0) (i : Fin N) :
    E.prob i = 1 / (N : ℝ) := by
  have hall : ∀ j : Fin N, E.prob j = E.prob i := by
    intro j
    have h := E.swap_invariant (Equiv.swap i j) i
    simpa using h
  have hsum : ∑ j : Fin N, E.prob j = (N : ℝ) * E.prob i := by
    simp [hall]
  rw [E.normalized] at hsum
  field_simp [hN]
  linarith

theorem born_rule_from_envariant_ensemble (S : Type u)
    (_hcantor : Cardinal.mk S < Cardinal.mk (Set S))
    {N : ℕ} (E : EnvariantEnsemble N) (hN : (N : ℝ) ≠ 0)
    (B : Finset (Fin N)) (c_k : ℂ)
    (hamp : ‖c_k‖ ^ 2 = (B.card : ℝ) / (N : ℝ)) :
    (∑ i ∈ B, E.prob i) = ‖c_k‖ ^ 2 := by
  have hunif : ∀ i ∈ B, E.prob i = 1 / (N : ℝ) := fun i _ =>
    envariant_swap_forces_uniform E hN i
  rw [Finset.sum_congr rfl hunif, Finset.sum_const, nsmul_eq_mul, hamp]
  ring

/-! ### Part III, Applied Proposition 9: Scale-Coupled Wilsonian RG Semigroup -/

structure FCoalgebra (F : Type u → Type u) where
  Carrier : Type u
  step : Carrier → F Carrier

structure CoalgebraHom {F : Type u → Type u}
    (F_map : ∀ {A B : Type u}, (A → B) → F A → F B)
    (C₁ C₂ : FCoalgebra F) where
  toFun : C₁.Carrier → C₂.Carrier
  comm : ∀ s : C₁.Carrier, C₂.step (toFun s) = F_map toFun (C₁.step s)

structure WilsonianRGHierarchy (F : Type u → Type u)
    (F_map : ∀ {A B : Type u}, (A → B) → F A → F B)
    (F_comp : ∀ {A B C : Type u} (g : B → C) (f : A → B) (x : F A),
      F_map (g ∘ f) x = F_map g (F_map f x)) where
  manifold : BidirectionalManifold.{u}
  coalg : ∀ k : ℤ, FCoalgebra F
  carrier_eq : ∀ k : ℤ, (coalg k).Carrier = manifold.State k
  coarseGrain : ∀ k : ℤ, CoalgebraHom F_map (coalg (k - 1)) (coalg k)
  respects_scale_order : ∀ (k : ℤ) (c : (coalg (k - 1)).Carrier),
    manifold.succeeds (k - 1)
      (carrier_eq (k - 1) ▸ c)
      (have hk : k = k - 1 + 1 := by omega
       hk ▸ (carrier_eq k ▸ (coarseGrain k).toFun c))

theorem rg_step_advances_manifold {F : Type u → Type u}
    {F_map : ∀ {A B : Type u}, (A → B) → F A → F B}
    {F_comp : ∀ {A B C : Type u} (g : B → C) (f : A → B) (x : F A),
      F_map (g ∘ f) x = F_map g (F_map f x)}
    (H : WilsonianRGHierarchy F F_map F_comp) (k : ℤ) (c : (H.coalg (k - 1)).Carrier) :
    ∃ s_next : H.manifold.State (k - 1 + 1),
      H.manifold.succeeds (k - 1) (H.carrier_eq (k - 1) ▸ c) s_next :=
  ⟨_, H.respects_scale_order k c⟩

def rg_semigroup_compose {F : Type u → Type u}
    {F_map : ∀ {A B : Type u}, (A → B) → F A → F B}
    (F_comp : ∀ {A B C : Type u} (g : B → C) (f : A → B) (x : F A),
      F_map (g ∘ f) x = F_map g (F_map f x))
    {C₁ C₂ C₃ : FCoalgebra F}
    (π₂ : CoalgebraHom F_map C₂ C₃) (π₁ : CoalgebraHom F_map C₁ C₂) :
    CoalgebraHom F_map C₁ C₃ where
  toFun := π₂.toFun ∘ π₁.toFun
  comm := by
    intro s
    simp only [Function.comp_apply]
    rw [π₂.comm, π₁.comm, F_comp]

theorem cft_fixed_point_iff_scale_invariant {Mor : Type u}
    (C : ObjectFreeCategory Mor) (Γ_RG : Endofunctor C)
    (e : Mor) (he : IsIdentity C e) :
    (∀ f, C.tgt e = C.src f ↔ C.tgt (Γ_RG.map e) = C.src f) ↔ Γ_RG.map e = e :=
  persistence_iff_gamma_invariant C Γ_RG e he

/-! ### Part III.2: Overlap-Computed Entanglement Metric (`-ln I(U : W)`) -/

def SharedHypersetOverlap (U W : Hyperset.{u}) : Type (u + 1) :=
  { x : Hyperset.{u} // Hyperset.mem x U ∧ Hyperset.mem x W }

noncomputable def mutualInfoFromOverlap (n : ℕ) : ℝ :=
  Real.log (1 + (n : ℝ))

theorem decoupled_zero_mutual_info : mutualInfoFromOverlap 0 = 0 := by
  simp [mutualInfoFromOverlap]

theorem overlap_entanglement_distance_monotone (n₁ n₂ : ℕ)
    (hpos : 1 ≤ n₂) (hle : n₂ ≤ n₁) :
    -Real.log (mutualInfoFromOverlap n₁) ≤ -Real.log (mutualInfoFromOverlap n₂) := by
  have h1 : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hpos
  have h2 : (n₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hle
  have hlog2 : 0 < mutualInfoFromOverlap n₂ := by
    unfold mutualInfoFromOverlap
    apply Real.log_pos
    linarith
  have hlog_le : mutualInfoFromOverlap n₂ ≤ mutualInfoFromOverlap n₁ := by
    unfold mutualInfoFromOverlap
    apply Real.log_le_log
    · linarith
    · linarith
  exact neg_le_neg (Real.log_le_log hlog2 hlog_le)

end RecursiveProcessCosmopsychism.VolumeII
