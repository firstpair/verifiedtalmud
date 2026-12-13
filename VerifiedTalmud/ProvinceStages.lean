import VerifiedTalmud.Catalog

namespace Talmud.ProvinceStages
open Catalog
set_option autoImplicit false

/- Treat the figures as successive additions in the English reading.
   Compare with the counterreading of cumulative milestones. -/
def expansion (speaker ruler : Person) (a b c total : Nat) :=
  speaker = «rav-chisda» ∧ ruler = «ahasuerus» ∧ total = a+b+c

theorem milestone (a b c n : Nat) (h : expansion «rav-chisda» «ahasuerus» a b c n) :
    n = c ↔ a = 0 ∧ b = 0 := by
  have := h.2.2
  omega

theorem recover_middle (b n : Nat) (h : expansion «rav-chisda» «ahasuerus» 7 b 100 n) :
    n = 127 ↔ b = 20 := by
  have := h.2.2
  omega

theorem total_ambiguous :
    ∃ a b c, expansion «rav-chisda» «ahasuerus» a b c 127 ∧
      a < b ∧ b < c ∧ a ≠ 7 ∧ b ≠ 20 ∧ c ≠ 100 := by
  exact ⟨8,21,98,⟨rfl,rfl,rfl⟩,by decide⟩

end Talmud.ProvinceStages
