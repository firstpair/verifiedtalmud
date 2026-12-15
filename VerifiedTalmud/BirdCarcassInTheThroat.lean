import VerifiedTalmud.Catalog
/-! 42b:13–14. The flags mark that the throat counts as swallowed (encapsulated) and that the impurity is by carrying. Swallowed impurity does not defile; a concealed place, though it does not defile by touch, still defiles by carrying. The flags mark that the place is swallowed and that it is concealed. Neither defiles by touch, so contact defiles only when it is neither. No catalog person is named in these paragraphs. -/
namespace Talmud.BirdCarcassInTheThroat
open Catalog

def paragraph13 : List String := ["איבעיא", "להו", "מקום", "נבלת", "עוף", "טהור", "בלוע", "הוי", "או", "בית", "הסתרים", "הוי"]
def paragraph14 : List String := ["למאי", "נפקא", "מינה", "כגון", "שתחב", "לו", "חבירו", "כזית", "נבלה", "לתוך", "פיו", "אי", "אמרת", "בלוע", "הוי", "טומאה", "בלועה", "לא", "מטמיא", "(אלא", "אי)", "אמרת", "בית", "הסתרים", "הוי", "נהי", "נמי", "דבמגע", "לא", "מטמא", "במשא", "מיהא", "מטמא"]

def words : List String := paragraph13 ++ paragraph14
abbrev defiles (encapsulated byCarrying : Bool) : Bool := !encapsulated && byCarrying
abbrev defilesByTouch (encapsulated concealed : Bool) : Bool := !encapsulated && !concealed

theorem textualCase (e c : Bool) :
    ((words.drop 42).take 3 = ["במשא", "מיהא", "מטמא"]) ∧
    (defiles e c = true ↔ e = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem consequence (e c : Bool) :
    ((words.drop 37).take 5 = ["נהי", "נמי", "דבמגע", "לא", "מטמא"]) ∧
    (defilesByTouch e c = false ↔ e = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.BirdCarcassInTheThroat
