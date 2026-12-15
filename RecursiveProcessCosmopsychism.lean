import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Int.Basic

/-!
# Recursive Process Cosmopsychism: Complete Formal Verification of Theorems 1–3
Author: Ronin O'Donnchadh (2026) — Verified on Lean v4.24.0
-/

universe u

namespace RecursiveProcessCosmopsychism

structure APG where
  Vertex : Type u
  edge : Vertex → Vertex → Prop
  root : Vertex

def IsBisimulation (G₁ G₂ : APG.{u}) (R : G₁.Vertex → G₂.Vertex → Prop) : Prop :=
  R G₁.root G₂.root ∧
  ∀ x y, R x y →
    (∀ x', G₁.edge x x' → ∃ y', G₂.edge y y' ∧ R x' y') ∧
    (∀ y', G₂.edge y y' → ∃ x', G₁.edge x x' ∧ R x' y')

def Bisimilar (G₁ G₂ : APG.{u}) : Prop :=
  ∃ R, IsBisimulation G₁ G₂ R

theorem bisimilar_refl (G : APG.{u}) : Bisimilar G G := by
  refine ⟨Eq, rfl, ?_⟩
  intro x y hxy
  subst hxy
  exact ⟨fun x' hx => ⟨x', hx, rfl⟩, fun y' hy => ⟨y', hy, rfl⟩⟩

theorem bisimilar_symm {G₁ G₂ : APG.{u}} (h : Bisimilar G₁ G₂) : Bisimilar G₂ G₁ := by
  rcases h with ⟨R, hroot, hstep⟩
  refine ⟨fun y x => R x y, hroot, ?_⟩
  intro y x hR
  obtain ⟨hfwd, hbwd⟩ := hstep x y hR
  exact ⟨hbwd, hfwd⟩

theorem bisimilar_trans {G₁ G₂ G₃ : APG.{u}}
    (h₁₂ : Bisimilar G₁ G₂) (h₂₃ : Bisimilar G₂ G₃) : Bisimilar G₁ G₃ := by
  rcases h₁₂ with ⟨R₁₂, hroot₁₂, hstep₁₂⟩
  rcases h₂₃ with ⟨R₂₃, hroot₂₃, hstep₂₃⟩
  refine ⟨fun x z => ∃ y, R₁₂ x y ∧ R₂₃ y z, ⟨G₂.root, hroot₁₂, hroot₂₃⟩, ?_⟩
  intro x z ⟨y, hxy, hyz⟩
  constructor
  · intro x' hx'
    obtain ⟨y', hy', hR₁₂'⟩ := (hstep₁₂ x y hxy).1 x' hx'
    obtain ⟨z', hz', hR₂₃'⟩ := (hstep₂₃ y z hyz).1 y' hy'
    exact ⟨z', hz', y', hR₁₂', hR₂₃'⟩
  · intro z' hz'
    obtain ⟨y', hy', hR₂₃'⟩ := (hstep₂₃ y z hyz).2 z' hz'
    obtain ⟨x', hx', hR₁₂'⟩ := (hstep₁₂ x y hxy).2 y' hy'
    exact ⟨x', hx', y', hR₁₂', hR₂₃'⟩

instance apgSetoid : Setoid APG.{u} where
  r := Bisimilar
  iseqv := ⟨bisimilar_refl, bisimilar_symm, bisimilar_trans⟩

def Hyperset : Type (u + 1) := Quotient apgSetoid.{u}

def APG.subAt (G : APG.{u}) (v : G.Vertex) : APG.{u} :=
  { Vertex := G.Vertex, edge := G.edge, root := v }

def APGMem (G₁ G₂ : APG.{u}) : Prop :=
  ∃ v, G₂.edge G₂.root v ∧ Bisimilar G₁ (G₂.subAt v)

theorem apgMem_respects_bisim {G₁ G₁' G₂ G₂' : APG.{u}}
    (h₁ : Bisimilar G₁ G₁') (h₂ : Bisimilar G₂ G₂') :
    APGMem G₁ G₂ ↔ APGMem G₁' G₂' := by
  suffices ∀ {A A' B B' : APG.{u}}, Bisimilar A A' → Bisimilar B B' →
      APGMem A B → APGMem A' B' from
    ⟨this h₁ h₂, this (bisimilar_symm h₁) (bisimilar_symm h₂)⟩
  intro A A' B B' hA hB ⟨v, hv, hAv⟩
  rcases hB with ⟨R, hroot, hstep⟩
  obtain ⟨v', hv', hRv⟩ := (hstep B.root B'.root hroot).1 v hv
  refine ⟨v', hv', ?_⟩
  have hsub : Bisimilar (B.subAt v) (B'.subAt v') := ⟨R, hRv, hstep⟩
  exact bisimilar_trans (bisimilar_symm hA) (bisimilar_trans hAv hsub)

def Hyperset.mem (x y : Hyperset.{u}) : Prop :=
  Quotient.liftOn₂ x y APGMem (fun _ _ _ _ h₁ h₂ => propext (apgMem_respects_bisim h₁ h₂))

def OmegaAPG : APG.{u + 1} where
  Vertex := Option (Σ G : APG.{u}, G.Vertex)
  edge
    | none, none => True
    | none, some _ => True
    | some ⟨G₁, v₁⟩, some ⟨G₂, v₂⟩ => ∃ (hG : G₁ = G₂), G₁.edge v₁ (hG ▸ v₂)
    | some _, none => False
  root := none

def Omega : Hyperset.{u + 1} := Quotient.mk _ OmegaAPG

theorem omega_self_containing : Hyperset.mem Omega Omega := by
  change APGMem OmegaAPG OmegaAPG
  exact ⟨none, trivial, bisimilar_refl OmegaAPG⟩

def AwarenessOpAPG (G : APG.{u}) : APG.{u} where
  Vertex := Option G.Vertex
  edge
    | none, none => True
    | none, some v => G.edge G.root v
    | some v₁, some v₂ => G.edge v₁ v₂
    | some _, none => False
  root := none

theorem omega_fixed_point :
    Quotient.mk apgSetoid (AwarenessOpAPG OmegaAPG) = Omega := by
  apply Quotient.sound
  let R : Option OmegaAPG.Vertex → OmegaAPG.Vertex → Prop := fun x y =>
    match x, y with
    | none, none => True
    | some v₁, v₂ => v₁ = v₂
    | none, some _ => False
  refine ⟨R, trivial, ?_⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none =>
      constructor
      · intro x' hx'
        cases x' with
        | none => exact ⟨none, trivial, trivial⟩
        | some v => exact ⟨v, hx', rfl⟩
      · intro y' hy'
        cases y' with
        | none => exact ⟨none, trivial, trivial⟩
        | some p => exact ⟨some (some p), hy', rfl⟩
    | some _ => exact False.elim hxy
  | some v₁ =>
    change v₁ = y at hxy
    subst hxy
    constructor
    · intro x' hx'
      cases x' with
      | none => exact False.elim hx'
      | some v => exact ⟨v, hx', rfl⟩
    · intro y' hy'
      exact ⟨some y', hy', rfl⟩

theorem internal_cantor_gradient (S : Type u) :
    Cardinal.mk S < Cardinal.mk (Set S) := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor (Cardinal.mk S)

structure BidirectionalManifold where
  State : ℤ → Type u
  nonempty_state : ∀ k : ℤ, Nonempty (State k)
  precedes : ∀ k : ℤ, State (k - 1) → State k → Prop
  succeeds : ∀ k : ℤ, State k → State (k + 1) → Prop
  no_floor : ∀ (k : ℤ) (s : State k), ∃ s_prev : State (k - 1), precedes k s_prev s
  no_ceiling : ∀ (k : ℤ) (s : State k), ∃ s_next : State (k + 1), succeeds k s s_next

noncomputable def complete_descending_trajectory
    (M : BidirectionalManifold.{u}) (k : ℤ) (s₀ : M.State k) :
    ∀ n : ℕ, M.State (k - (n : ℤ))
  | 0 =>
    have h : k = k - ((0 : ℕ) : ℤ) := by omega
    h ▸ s₀
  | n + 1 =>
    let prev := complete_descending_trajectory M k s₀ n
    let step := Classical.choose (M.no_floor (k - (n : ℤ)) prev)
    have h : (k - (n : ℤ)) - 1 = k - (((n + 1 : ℕ) : ℤ)) := by omega
    h ▸ step

theorem descending_trajectory_coherent
    (M : BidirectionalManifold.{u}) (k : ℤ) (s₀ : M.State k) (n : ℕ) :
    ∃ s_prev : M.State ((k - (n : ℤ)) - 1),
      M.precedes (k - (n : ℤ)) s_prev (complete_descending_trajectory M k s₀ n) :=
  M.no_floor (k - (n : ℤ)) (complete_descending_trajectory M k s₀ n)

noncomputable def complete_ascending_trajectory
    (M : BidirectionalManifold.{u}) (k : ℤ) (s₀ : M.State k) :
    ∀ n : ℕ, M.State (k + (n : ℤ))
  | 0 =>
    have h : k = k + ((0 : ℕ) : ℤ) := by omega
    h ▸ s₀
  | n + 1 =>
    let prev := complete_ascending_trajectory M k s₀ n
    let step := Classical.choose (M.no_ceiling (k + (n : ℤ)) prev)
    have h : (k + (n : ℤ)) + 1 = k + (((n + 1 : ℕ) : ℤ)) := by omega
    h ▸ step

theorem ascending_trajectory_coherent
    (M : BidirectionalManifold.{u}) (k : ℤ) (s₀ : M.State k) (n : ℕ) :
    ∃ s_next : M.State ((k + (n : ℤ)) + 1),
      M.succeeds (k + (n : ℤ)) (complete_ascending_trajectory M k s₀ n) s_next :=
  M.no_ceiling (k + (n : ℤ)) (complete_ascending_trajectory M k s₀ n)

structure ObjectFreeCategory (Mor : Type u) where
  src : Mor → Mor
  tgt : Mor → Mor
  comp : ∀ (g f : Mor), tgt f = src g → Mor
  src_idempotent : ∀ f, src (src f) = src f
  tgt_idempotent : ∀ f, tgt (tgt f) = tgt f
  src_tgt : ∀ f, tgt (src f) = src f
  tgt_src : ∀ f, src (tgt f) = tgt f
  comp_src : ∀ g f (h : tgt f = src g), src (comp g f h) = src f
  comp_tgt : ∀ g f (h : tgt f = src g), tgt (comp g f h) = tgt g
  id_comp : ∀ f, comp f (src f) (src_tgt f) = f
  comp_id : ∀ f, comp (tgt f) f (tgt_src f).symm = f
  assoc : ∀ (k g f : Mor) (hgf : tgt f = src g) (hkg : tgt g = src k),
    comp (comp k g hkg) f (hgf.trans (comp_src k g hkg).symm) =
    comp k (comp g f hgf) ((comp_tgt g f hgf).trans hkg)

def IsIdentity {Mor : Type u} (C : ObjectFreeCategory Mor) (e : Mor) : Prop :=
  C.src e = e ∧ C.tgt e = e

theorem comp_congr {Mor : Type u} (C : ObjectFreeCategory Mor)
    {g₁ g₂ f₁ f₂ : Mor} (hg : g₁ = g₂) (hf : f₁ = f₂)
    (h₁ : C.tgt f₁ = C.src g₁) (h₂ : C.tgt f₂ = C.src g₂) :
    C.comp g₁ f₁ h₁ = C.comp g₂ f₂ h₂ := by
  subst hg
  subst hf
  rfl

theorem identity_idempotent {Mor : Type u} (C : ObjectFreeCategory Mor)
    (e : Mor) (he : IsIdentity C e) :
    C.comp e e (he.2.trans he.1.symm) = e := by
  have h1 : C.comp e (C.src e) (C.src_tgt e) = e := C.id_comp e
  have h2 : C.comp e e (he.2.trans he.1.symm) = C.comp e (C.src e) (C.src_tgt e) :=
    comp_congr C rfl he.1.symm _ _
  exact h2.trans h1

theorem identity_determined_by_profile {Mor : Type u} (C : ObjectFreeCategory Mor)
    (e₁ e₂ : Mor) (he₁ : IsIdentity C e₁) (he₂ : IsIdentity C e₂)
    (hdom : ∀ f, C.tgt e₁ = C.src f ↔ C.tgt e₂ = C.src f) :
    e₁ = e₂ := by
  have h1 : C.tgt e₁ = C.src e₁ := he₁.2.trans he₁.1.symm
  have h2 : C.tgt e₂ = C.src e₁ := (hdom e₁).mp h1
  have step1 : e₁ = C.tgt e₂ := he₁.1.symm.trans h2.symm
  exact step1.trans he₂.2

structure Endofunctor {Mor : Type u} (C : ObjectFreeCategory Mor) where
  map : Mor → Mor
  map_src : ∀ f, map (C.src f) = C.src (map f)
  map_tgt : ∀ f, map (C.tgt f) = C.tgt (map f)
  map_comp : ∀ (g f : Mor) (h : C.tgt f = C.src g),
    map (C.comp g f h) =
      C.comp (map g) (map f) ((map_tgt f).symm.trans ((congrArg map h).trans (map_src g)))

theorem gamma_preserves_identity {Mor : Type u} (C : ObjectFreeCategory Mor)
    (Γ : Endofunctor C) (e : Mor) (he : IsIdentity C e) :
    IsIdentity C (Γ.map e) := by
  constructor
  · rw [← Γ.map_src, he.1]
  · rw [← Γ.map_tgt, he.2]

theorem persistence_iff_gamma_invariant {Mor : Type u} (C : ObjectFreeCategory Mor)
    (Γ : Endofunctor C) (e : Mor) (he : IsIdentity C e) :
    (∀ f, C.tgt e = C.src f ↔ C.tgt (Γ.map e) = C.src f) ↔ Γ.map e = e := by
  constructor
  · intro hdom
    have hΓe := gamma_preserves_identity C Γ e he
    exact (identity_determined_by_profile C e (Γ.map e) he hΓe hdom).symm
  · intro hfix f
    rw [hfix]

end RecursiveProcessCosmopsychism
