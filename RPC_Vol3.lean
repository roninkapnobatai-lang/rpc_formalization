import RecursiveProcessCosmopsychism
import Volume2_QFT
import Volume2_Holonomy

/-!
# Recursive Process Cosmopsychism: Volume III — Truth in the Face of Intersubjectivity
Author: Ronin O'Donnchadh (2026)
-/

universe u

namespace RecursiveProcessCosmopsychism.VolumeIII

open RecursiveProcessCosmopsychism
open RecursiveProcessCosmopsychism.VolumeII
open RecursiveProcessCosmopsychism.VolumeII.Holonomy

/-! ### 1. Mutable Regimes & Cardinality-Coupled Intersubjective Overlap -/

structure Regime {Mor : Type u} (C : ObjectFreeCategory Mor)
    (M : BidirectionalManifold.{u}) where
  Γ : Endofunctor C
  scale : ℤ
  state : M.State scale

/-- `cut` lives in `Hyperset.{u + 1}` to match `Omega.{u} : Hyperset.{u + 1}` cleanly. -/
structure CognitiveNode where
  cut : Hyperset.{u + 1}
  registered : Hyperset.mem cut Omega.{u}

/-- Explicit universe annotation `.{u + 1}` on `SharedHypersetOverlap` matching `cut`. -/
structure IntersubjectiveOverlap (U W : CognitiveNode.{u}) where
  distinct_nodes : U.cut ≠ W.cut
  overlap_elements : Finset (SharedHypersetOverlap.{u + 1} U.cut W.cut)
  nonempty_overlap : overlap_elements.Nonempty

def IntersubjectiveOverlap.count {U W : CognitiveNode.{u}}
    (ov : IntersubjectiveOverlap U W) : ℕ :=
  ov.overlap_elements.card

theorem IntersubjectiveOverlap.one_le_count {U W : CognitiveNode.{u}}
    (ov : IntersubjectiveOverlap U W) :
    1 ≤ ov.count :=
  Finset.card_pos.mpr ov.nonempty_overlap

theorem intersubjective_overlap_positive_info {U W : CognitiveNode.{u}}
    (ov : IntersubjectiveOverlap U W) :
    mutualInfoFromOverlap ov.count > 0 := by
  have h1 : (1 : ℝ) ≤ (ov.count : ℝ) := by exact_mod_cast ov.one_le_count
  unfold mutualInfoFromOverlap
  apply Real.log_pos
  linarith

/-! ### 2. Earned Relational Invariance & Holonomic Decoherence -/

structure EarnedInvariance {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} (R : Regime C M) where
  loop : CompositeHolonomicLoop C R.Γ
  node₁ : CognitiveNode.{u}
  node₂ : CognitiveNode.{u}
  overlap : IntersubjectiveOverlap node₁ node₂




/-- Theorem 2 (Volume III): Earned invariance persists across iterative endofunctorial
    updates whenever the composed relational profile remains Γ-invariant. -/
theorem earned_invariance_persists_profile
    {Mor : Type u} (C : ObjectFreeCategory Mor) (Γ : Endofunctor C)
    (g f : Mor) (hcomp : C.tgt f = C.src g)
    (h_inv_g : Γ.map g = g) (h_inv_f : Γ.map f = f) :
    Γ.map (C.comp g f hcomp) = C.comp g f hcomp := by
  rw [Γ.map_comp g f hcomp]
  exact comp_congr C h_inv_g h_inv_f _ hcomp


theorem earned_loop_shrinkage_damps {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} {R : Regime C M}
    (h_inv : EarnedInvariance R) (χ : HolonomyCharacter C)
    (n_max : ℕ) (hn_gt : n_max > h_inv.overlap.count)
    (h_bridge : χ.phase_im h_inv.loop.e =
      gammaImFromOverlapCounts h_inv.overlap.count n_max)
    (c : ℂ) (hc : c ≠ 0) :
    ‖c‖ ^ 2 > ‖(χ.weight h_inv.loop.f_out * χ.weight h_inv.loop.f_in) * c‖ ^ 2 :=
  (shrinking_overlap_causes_damping h_inv.loop χ h_inv.overlap.count n_max
    h_inv.overlap.one_le_count hn_gt h_bridge c hc).2.2

/-! ### 3. Self-Modifying Formalization & Non-Teleological Openness -/

structure FormalizationStep {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} (prior : Regime C M) where
  earned : EarnedInvariance prior
  posteriorΓ : Endofunctor C
  nextState : M.State (prior.scale + 1)
  horizon_advances : M.succeeds prior.scale prior.state nextState
  breaks_fixpoint : posteriorΓ.map earned.loop.e ≠ earned.loop.e

def FormalizationStep.posterior {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} {prior : Regime C M}
    (step : FormalizationStep prior) : Regime C M where
  Γ := step.posteriorΓ
  scale := prior.scale + 1
  state := step.nextState

theorem FormalizationStep.mutates_endofunctor {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} {prior : Regime C M}
    (step : FormalizationStep prior) :
    prior.Γ.map ≠ step.posterior.Γ.map := by
  intro h_eq
  have h_prior_fix : prior.Γ.map step.earned.loop.e = step.earned.loop.e :=
    step.earned.loop.gamma_invariant
  have h_at_e : prior.Γ.map step.earned.loop.e = step.posterior.Γ.map step.earned.loop.e :=
    congrFun h_eq step.earned.loop.e
  rw [h_prior_fix] at h_at_e
  exact step.breaks_fixpoint h_at_e.symm

theorem no_teleological_closure {Mor : Type u} {C : ObjectFreeCategory Mor}
    {M : BidirectionalManifold.{u}} (prior : Regime C M)
    (h_inv : EarnedInvariance prior)
    (Γ_mut : Endofunctor C) (h_mut : Γ_mut.map h_inv.loop.e ≠ h_inv.loop.e) :
    ∃ step : FormalizationStep prior, prior.Γ.map ≠ step.posterior.Γ.map := by
  obtain ⟨s_next, h_succ⟩ := M.no_ceiling prior.scale prior.state
  let step : FormalizationStep prior := {
    earned := h_inv
    posteriorΓ := Γ_mut
    nextState := s_next
    horizon_advances := h_succ
    breaks_fixpoint := h_mut
  }
  exact ⟨step, step.mutates_endofunctor⟩

/-- Identity Endofunctor on any `ObjectFreeCategory Mor` (used for the non-vacuity witness). -/
def idEndofunctor {Mor : Type u} (C : ObjectFreeCategory Mor) : Endofunctor C where
  map := fun f => f
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Full Concrete `Regime` & `FormalizationStep` Non-Vacuity Witness at any scale `k : ℤ`. -/
theorem nontrivial_full_formalization_witness (k : ℤ)
    (n₁ n₂ : CognitiveNode.{u}) (ov : IntersubjectiveOverlap n₁ n₂) :
    let prior : Regime nonTrivialCategory.{u} nonTrivialManifold.{u} := {
      Γ := idEndofunctor nonTrivialCategory.{u}
      scale := k
      state := ULift.up true
    }
    ∃ step : FormalizationStep prior, prior.Γ.map ≠ step.posterior.Γ.map := by
  let prior : Regime nonTrivialCategory.{u} nonTrivialManifold.{u} := {
    Γ := idEndofunctor nonTrivialCategory.{u}
    scale := k
    state := ULift.up true
  }
  let e := ULift.up.{u} true
  let loop : CompositeHolonomicLoop nonTrivialCategory.{u} prior.Γ := {
    e := e
    f_in := e
    f_out := e
    is_id := ⟨rfl, rfl⟩
    composable := rfl
    closed_cycle := rfl
    gamma_invariant := rfl
  }
  let h_inv : EarnedInvariance prior := {
    loop := loop
    node₁ := n₁
    node₂ := n₂
    overlap := ov
  }
  have h_mut : nonTrivialEndofunctor.{u}.map h_inv.loop.e ≠ h_inv.loop.e := by
    intro h
    have hdown := congrArg ULift.down h
    exact nomatch hdown
  exact no_teleological_closure prior h_inv nonTrivialEndofunctor.{u} h_mut

end RecursiveProcessCosmopsychism.VolumeIII

-- Axiom audit: verify zero custom axioms and zero `sorryAx` across all Volume III theorems.
#print axioms RecursiveProcessCosmopsychism.VolumeIII.intersubjective_overlap_positive_info
#print axioms RecursiveProcessCosmopsychism.VolumeIII.earned_invariance_persists_profile
#print axioms RecursiveProcessCosmopsychism.VolumeIII.earned_loop_shrinkage_damps
#print axioms RecursiveProcessCosmopsychism.VolumeIII.FormalizationStep.mutates_endofunctor
#print axioms RecursiveProcessCosmopsychism.VolumeIII.no_teleological_closure
#print axioms RecursiveProcessCosmopsychism.VolumeIII.nontrivial_full_formalization_witness
