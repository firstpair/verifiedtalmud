import VerifiedTalmud.Catalog
/-! 12b:5–6. The first flag marks the verse “her husband sustains it and her husband nullifies it”, the second the view that a husband may nullify in advance. Without the verse, a steward could nullify where advance nullification is allowed. The first flag marks advance nullification, the second the husband’s fear that he may forget, be angry or be busy. Rabbi Eliezer here is Rabbi Eliezer ben Hyrcanus, who holds that advance nullification works. -/
namespace Talmud.StewardAndAdvanceNullification
open Catalog

def paragraph5 : List String := ["קס\"ד", "כי", "אמר", "רבי", "יאשיה", "אליבא", "דרבנן", "דאמרי", "לא", "מצי", "מיפר", "ואי", "לאו", "דאמר", "רחמנא", "אישה", "יקימנו", "ואישה", "יפירנו", "אפוטרופוס", "הוה", "מיפר"]
def paragraph6 : List String := ["ודלמא", "אליבא", "דרבי", "אליעזר", "דאמר", "מצי", "מיפר", "אי", "הכי", "למה", "לי", "לשוויי", "שליח", "ליפר", "לה", "איהו", "קסבר", "דלמא", "משתלינא", "או", "רתחנא", "או", "מיטרידנא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev stewardNullifies (husbandOnlyVerse advanceAllowed : Bool) : Bool := !husbandOnlyVerse && advanceAllowed
abbrev appointsAgent (advanceAllowed mayForget : Bool) : Bool := advanceAllowed && mayForget

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 3).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 4 = ["אישה", "יקימנו", "ואישה", "יפירנו"]) ∧
    (stewardNullifies true a = false ∧ stewardNullifies false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 5 = ["קסבר", "דלמא", "משתלינא", "או", "רתחנא"]) ∧
    (appointsAgent true f = f ∧ appointsAgent false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StewardAndAdvanceNullification
