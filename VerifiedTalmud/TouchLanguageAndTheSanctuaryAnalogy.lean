import VerifiedTalmud.Catalog
/-! 33b:6–8. In Reish Lakish’s reading, separate a warning from the explicit wording of touch and one derived for eating through the comparison with sanctuary entry. The baraita tests the latter against a touch-only reading. Assume the distinction in the continuation. In the two alternatives considered, the life-forfeiture consequence required by the sanctuary analogy belongs to eating alone. This selects the second coordinate even when a touching warning also holds. -/
namespace Talmud.TouchLanguageAndTheSanctuaryAnalogy
open Catalog

def paragraph6 : List String := ["טמא", "שנגע", "בקודש", "מדאפקה", "רחמנא", "בלשון", "נגיעה", "אזהרה", "לאוכל", "מדאיתקש", "קודש", "למקדש"]
def paragraph7 : List String := ["תניא", "כוותיה", "דריש", "לקיש", "בכל", "קודש", "לא", "תגע", "אזהרה", "לאוכל", "אתה", "אומר", "אזהרה", "לאוכל", "או", "אינו", "אלא", "לנוגע"]
def paragraph8 : List String := ["תלמוד", "לומר", "בכל", "קודש", "לא", "תגע", "ואל", "המקדש", "לא", "תבא", "מקיש", "קודש", "למקדש", "מה", "מקדש", "דבר", "שיש", "בו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context33bp7 : List String := ["תניא", "כוותיה", "דריש", "לקיש", "בכל", "קודש", "לא", "תגע", "אזהרה", "לאוכל", "אתה", "אומר", "אזהרה", "לאוכל", "או", "אינו", "אלא", "לנוגע"]
def context34ap1 : List String := ["נטילת", "נשמה", "אף", "קודש", "דבר", "שיש", "בו", "נטילת", "נשמה", "ואי", "בנוגע", "נטילת", "נשמה", "מי", "איכא", "אלא", "באכילה"]
def readings (touchWord sanctuary : Bool) := (touchWord, sanctuary)
def passes (eating : Bool) := eating
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context33bp7.drop 2).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 2 = ["בלשון", "נגיעה"] ∧
     (words.drop 7).take 5 = ["אזהרה", "לאוכל", "מדאיתקש", "קודש", "למקדש"] ∧
     (words.drop 20).take 10 = ["אזהרה", "לאוכל", "אתה", "אומר", "אזהרה", "לאוכל", "או", "אינו", "אלא", "לנוגע"]) ∧
    (readings t true ≠ readings t false ∧ (readings t true).1 = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 3 = ["מקיש", "קודש", "למקדש"] ∧
     (words.drop 43).take 5 = ["מה", "מקדש", "דבר", "שיש", "בו"]) ∧
    (((context34ap1.drop 0).take 9 = ["נטילת", "נשמה", "אף", "קודש", "דבר", "שיש", "בו", "נטילת", "נשמה"] ∧ (context34ap1.drop 9).take 8 = ["ואי", "בנוגע", "נטילת", "נשמה", "מי", "איכא", "אלא", "באכילה"]) ∧ (passes e = (readings true true).2 ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TouchLanguageAndTheSanctuaryAnalogy
