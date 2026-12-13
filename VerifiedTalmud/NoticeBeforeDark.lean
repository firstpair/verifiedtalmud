import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 82a:13-14. Ashi distinguishes notice before dark from a decision before dark.
MODEL: Assume the decision follows notice. Use the first instant of night as cutoff and hold eventual acceptance fixed.
-/
namespace Talmud.NoticeBeforeDark
open Catalog

def timely (v : Option Person) (notice decideAt dusk : Nat) :=
  (if v=some «rav-ashi» then notice else decideAt)<dusk

theorem split (n d s : Nat) (_h : n≤d) :
    timely (some «rav-ashi») n d s ∧ ¬timely none n d s ↔ n<s ∧ s≤d := by
  simp [timely] <;> omega

theorem cutoff (n d : Nat) :
    (∃ s, timely (some «rav-ashi») n d s ∧ ¬timely none n d s) ↔ n<d := by
  simp only [timely]; simp; constructor
  · rintro ⟨s,h,k⟩; omega
  · intro h; exact ⟨d,h,by omega⟩

end Talmud.NoticeBeforeDark
