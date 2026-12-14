import VerifiedTalmud.Catalog
/-! 41b:4. A true flag means that most of the province rebelled. A false flag means only a minority did. The parable gives the extent of the rebellion as the only factor. -/
namespace Talmud.RebelliousProvinceRetinue
open Catalog

def words : List String := ["ותנא", "דבי", "רבי", "ישמעאל", "מפני", "מה", "נאמרה", "(ויקרא", "ד,", "ו)", "פרוכת", "הקדש", "בפר", "כהן", "משיח", "ולא", "נאמר", "בפר", "העלם", "דבר", "של", "צבור", "משל", "למלך", "בשר", "ודם", "שסרחה", "עליו", "מדינה", "אם", "מיעוטה", "סרחה", "פמליא", "שלו", "מתקיימת", "אם", "רובה", "סרחה", "אין", "פמליא", "שלו", "מתקיימת:"]

abbrev retinueStands (majority : Bool) := !majority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 6 = ["אם", "מיעוטה", "סרחה", "פמליא", "שלו", "מתקיימת"]) ∧
    (retinueStands m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 7 = ["אם", "רובה", "סרחה", "אין", "פמליא", "שלו", "מתקיימת:"]) ∧
    (retinueStands a ≠ retinueStands b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RebelliousProvinceRetinue
