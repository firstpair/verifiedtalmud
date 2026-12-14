import VerifiedTalmud.Catalog
/-! 45a:14–15. The flags mark expounding the vav of “and the fire” and limbs and fats not consumed the evening before. Rabbi Meir derives a separate arrangement for them; the Rabbis do not expound the vav. The flags mark the Rabbis’ view and limbs left unburned. They return them to the large arrangement. -/
namespace Talmud.MeirExpoundsTheVavOfTheFire
open Catalog

def paragraph14 : List String := ["ורבי", "מאיר", "איברים", "ופדרים", "שלא", "נתעכלו", "מבערב", "מנא", "ליה", "נפקא", "ליה", "מואש", "ורבנן", "וא\"ו", "לא", "דרשי"]
def paragraph15 : List String := ["ורבנן", "איברים", "ופדרים", "שלא", "נתעכלו", "מבערב", "מאי", "עביד", "להו", "מהדר", "להו", "למערכה", "גדולה", "דתניא", "מניין", "לאיברים", "ופדרים", "שלא", "נתעכלו", "מבערב"]

def words : List String := paragraph14 ++ paragraph15
abbrev extraArrangement (expoundsVav unburnedLimbs : Bool) := expoundsVav && unburnedLimbs
abbrev returnedToLarge (rabbananView unburned : Bool) := rabbananView && unburned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 3 = ["נפקא", "ליה", "מואש"]) ∧
    (extraArrangement true true = true ∧ extraArrangement false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 4 = ["מהדר", "להו", "למערכה", "גדולה"]) ∧
    (returnedToLarge true true = true ∧ returnedToLarge r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MeirExpoundsTheVavOfTheFire
