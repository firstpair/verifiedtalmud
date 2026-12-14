import VerifiedTalmud.Catalog
/-! 31b:9. A true flag marks his son Ḥiyya. The objection assumes that the law is the same for everyone. -/
namespace Talmud.RavAndHiyyaBeer
open Catalog

def words : List String := ["אמר", "רב", "האי", "שיכרא", "דארמאה", "שרי", "וחייא", "ברי", "לא", "נישתי", "מיניה", "מה", "נפשך", "אי", "שרי", "לכולי", "עלמא", "שרי", "אי", "אסיר", "לכולי", "עלמא", "אסיר"]

abbrev ravAllows (isHiyya : Bool) := !isHiyya
abbrev uniform (law _person : Bool) := law

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "האי"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 6).take 2 = ["וחייא", "ברי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 5).take 6 = ["שרי", "וחייא", "ברי", "לא", "נישתי", "מיניה"]) ∧
    (ravAllows a ≠ ravAllows b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (l a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 13).take 10 = ["אי", "שרי", "לכולי", "עלמא", "שרי", "אי", "אסיר", "לכולי", "עלמא", "אסיר"]) ∧
    (uniform l a = uniform l b) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases b <;> decide

end Talmud.RavAndHiyyaBeer
