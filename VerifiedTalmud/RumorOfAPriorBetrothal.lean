import VerifiedTalmud.Catalog
/-! 89b:9–10. The flags mark a rumor of a first betrothal and a second betrothal valid by Torah law. With both, she must leave the second until the matter is clarified. The flags mark the first betrothal proving invalid and the place voiding rumors. Nehardea, Shmuel’s own place, does not void rumors, so the reading fails. -/
namespace Talmud.RumorOfAPriorBetrothal
open Catalog

def paragraph9 : List String := ["אמר", "רב", "ירמיה", "בר", "אבא", "שלחו", "ליה", "מבי", "רב", "לשמואל", "ילמדנו", "רבינו", "יצא", "עליה", "קול", "מראשון", "ובא", "אחר", "וקדשה", "קידושי", "תורה", "מהו", "שלח", "להו", "תצא", "והעמידו", "הדבר", "על", "בוריו", "והודיעוני"]
def paragraph10 : List String := ["מאי", "(והעמידו", "הדבר", "על", "בוריו)", "אילימא", "דאי", "מגליא", "מילתא", "דקידושי", "דקמא", "לאו", "קידושי", "מעליא", "נינהו", "מבטלינן", "קלא", "והא", "נהרדעא", "אתרי'", "דשמואל", "הוא", "ולא", "מבטלי", "קלא", "אלא", "דאי", "מיגליא", "מילתא", "דקידושי", "קמא", "קידושי", "מעליא", "נינהו", "לא", "צריכה", "גט", "משני"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustLeave (rumorFirst secondByTorah : Bool) : Bool := rumorFirst && secondByTorah
abbrev rumorVoided (firstInvalid placeVoidsRumors : Bool) : Bool := firstInvalid && placeVoidsRumors

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 0).take 5 = ["אמר", "רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["מבי", "רב", "לשמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["לשמואל", "ילמדנו"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 5 = ["תצא", "והעמידו", "הדבר", "על", "בוריו"]) ∧
    (mustLeave r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 52).take 3 = ["ולא", "מבטלי", "קלא"]) ∧
    (rumorVoided f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RumorOfAPriorBetrothal
