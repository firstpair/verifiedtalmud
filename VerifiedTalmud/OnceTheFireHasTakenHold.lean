import VerifiedTalmud.Catalog
/-! 85b:12. Only when the fire has not yet taken hold of it. The flags mark the fire’s hold and the descent from the altar. Then even if it came down, it goes back up. -/
namespace Talmud.OnceTheFireHasTakenHold
open Catalog

def words : List String := ["כשם", "שאם", "עלה", "כו':", "אמר", "עולא", "לא", "שנו", "אלא", "שלא", "משלה", "בהן", "האור", "אבל", "משלה", "בהן", "האור", "יעלו"]

abbrev ascendsAgain (fireTookHold descended : Bool) : Bool := fireTookHold || !descended

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 4).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 6).take 7 = ["לא", "שנו", "אלא", "שלא", "משלה", "בהן", "האור"]) ∧
    (ascendsAgain false true = false ∧ ascendsAgain f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 13).take 5 = ["אבל", "משלה", "בהן", "האור", "יעלו"]) ∧
    (ascendsAgain true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OnceTheFireHasTakenHold
