import VerifiedTalmud.KalVachomer
import VerifiedTalmud.Catalog

namespace Talmud.VeniceLimit
open Catalog
set_option autoImplicit false

open KalVachomer

/- MODELING: measure relief from two residual statuses in order.
   Zero removes neither, one removes ziva alone, two removes both.
   The baseline for relief by this argument alone is zero. -/
def relief (speaker : Person) (asked : Nat) :=
  if speaker = «rabbi-eliezer-b-hyrcanus» then sages ⟨0,asked,1⟩ else asked

theorem ceiling (n : Nat) :
    relief «rabbi-eliezer-b-hyrcanus» n = 1 ↔ 0 < n := by
  simp [relief,sages]
  omega

theorem full_request :
    relief «rabbi-eliezer-b-hyrcanus» 2 < 2 ∧
    relief «rabbi-eliezer-b-hyrcanus» 2 = relief «rabbi-eliezer-b-hyrcanus» 1 ∧
    ¬ Defeated ⟨0,2,1⟩ := by
  simp [relief,sages,Defeated]

/- Test the coding against a second representation with independent
   requests. A request need not be an initial segment of the scale. -/
inductive Status | ziva | childbirth

def limited (p : Person) (request : Status → Prop) (s : Status) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ request s ∧ s = .ziva

theorem exact_scope (r : Status → Prop) :
    (∀ s, limited «rabbi-eliezer-b-hyrcanus» r s ↔ r s) ↔ ¬r .childbirth := by
  constructor
  · intro h hb
    have e := ((h .childbirth).mpr hb).2.2
    cases e
  · intro h s
    cases s <;> simp [limited,h]

theorem equal_counts_differ :
    ∃ r t : Status → Prop,
      (r .ziva ∧ ¬r .childbirth) ∧ (¬t .ziva ∧ t .childbirth) ∧
      (∃ s, limited «rabbi-eliezer-b-hyrcanus» r s) ∧
      ¬∃ s, limited «rabbi-eliezer-b-hyrcanus» t s := by
  refine ⟨fun s => s = .ziva,fun s => s = .childbirth,?_,?_,?_,?_⟩
  · simp
  · simp
  · exact ⟨.ziva,rfl,rfl,rfl⟩
  · rintro ⟨s,_,h,rfl⟩
    cases h

end Talmud.VeniceLimit
