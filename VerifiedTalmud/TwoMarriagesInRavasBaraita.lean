import VerifiedTalmud.Catalog
/-! 84a:12. Fix the woman and the two possible partners in the cited case. The positive partner flag designates the man specified by the condition. Evaluate the outcome after marriage. -/
namespace Talmud.TwoMarriagesInRavasBaraita
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא", "הרי", "זו", "לא", "תנשא", "לא", "לו", "ולא", "לאחר", "ואם", "נשאת", "לו", "לא", "תצא", "לאחר", "תצא:"]

abbrev mayBegin (_him : Bool) := false
abbrev mustLeave (him : Bool) := !him

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["לא", "תנשא", "לא", "לו", "ולא", "לאחר"]) ∧
    (mayBegin h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["ואם", "נשאת", "לו", "לא", "תצא", "לאחר", "תצא:"]) ∧
    ((mayBegin h = false ∧ mustLeave h = false) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoMarriagesInRavasBaraita
