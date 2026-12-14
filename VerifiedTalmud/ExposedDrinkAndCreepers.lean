import VerifiedTalmud.Catalog
/-! 31b:11. Shmuel addresses Ḥiyya bar Rav and cites his father. The second flag marks people who eat creeping things, whose bodies are heated by them. -/
namespace Talmud.ExposedDrinkAndCreepers
open Catalog

def words : List String := ["אמר", "שמואל", "כל", "השרצים", "יש", "להן", "ארס", "של", "נחש", "ממית", "של", "שרצים", "אינו", "ממית", "אמר", "ליה", "שמואל", "לחייא", "בר", "רב", "בר", "אריא", "תא", "ואימא", "לך", "מילתא", "מעלייתא", "דהוה", "אמר", "רב", "אבוך", "הכי", "אמר", "אבוך", "הני", "ארמאי", "זוקאני", "דהוו", "שתו", "גילויא", "ולא", "מתו", "איידי", "דאכלי", "שקצים", "ורמשים", "חביל", "גופייהו"]

abbrev toldTo (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rav-hiyya-b-rav» else none
abbrev died (drankExposed eatsCreepers : Bool) := drankExposed && !eatsCreepers

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 17).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 28).take 3 = ["אמר", "רב", "אבוך"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 9 = ["תא", "ואימא", "לך", "מילתא", "מעלייתא", "דהוה", "אמר", "רב", "אבוך"]) ∧
    (toldTo «shmuel-(amora)» = some «rav-hiyya-b-rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 37).take 11 = ["דהוו", "שתו", "גילויא", "ולא", "מתו", "איידי", "דאכלי", "שקצים", "ורמשים", "חביל", "גופייהו"]) ∧
    (died true e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExposedDrinkAndCreepers
