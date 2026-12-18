import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ProvinceStages
open Catalog
set_option autoImplicit false

/- Treat the figures as successive additions in the English reading.
   Compare with the counterreading of cumulative milestones. -/
def expansion (speaker ruler : Person) (a b c total : Nat) :=
  speaker = «rav-chisda» ∧ ruler = «ahasuerus» ∧ total = a+b+c

def attribution22 : List String := ["שבע", "ועשרים", "ומאה", "מדינה", "אמר", "רב", "חסדא", "בתחילה", "מלך", "על", "שבע", "ולבסוף", "מלך", "על", "עשרים", "ולבסוף", "מלך", "על", "מאה", "אלא", "מעתה", "(שמות", "ו,", "כ)", "ושני", "חיי", "עמרם", "שבע", "ושלשים", "ומאת", "שנה", "מאי", "דרשת", "ביה", "שאני", "הכא", "דקרא", "יתירא", "הוא", "מכדי", "כתיב", "מהודו", "ועד", "כוש", "שבע", "ועשרים", "ומאה", "מדינה", "למה", "לי", "ש\"מ", "לדרשה:"]

def participant (p : Person) : Bool :=
  if p = «amram» then decide ((attribution22.drop 26).take 1 = ["עמרם"]) else
  false

theorem milestone (a b c n : Nat) (h : expansion «rav-chisda» «ahasuerus» a b c n) :
    (participant «amram» = true) ∧
    (n = c ↔ a = 0 ∧ b = 0) := by
  refine ⟨by decide, ?_⟩
  have := h.2.2
  omega

theorem recover_middle (b n : Nat) (h : expansion «rav-chisda» «ahasuerus» 7 b 100 n) :
    (participant «amram» = true) ∧
    (n = 127 ↔ b = 20) := by
  refine ⟨by decide, ?_⟩
  have := h.2.2
  omega

theorem total_ambiguous :
    (participant «amram» = true) ∧
    (∃ a b c, expansion «rav-chisda» «ahasuerus» a b c 127 ∧
      a < b ∧ b < c ∧ a ≠ 7 ∧ b ≠ 20 ∧ c ≠ 100) := by
  refine ⟨by decide, ?_⟩
  exact ⟨8,21,98,⟨rfl,rfl,rfl⟩,by decide⟩

end Talmud.ProvinceStages
