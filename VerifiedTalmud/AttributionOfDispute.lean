import VerifiedTalmud.Catalog
/-! 22b:8–11. Treat earlier and alternate accounts independently. The modeled question is whether Rabbi Yehuda can also be the source of the ruling. -/
namespace Talmud.AttributionOfDispute
open Catalog

def words : List String := ["מאן", "דמתני", "הך", "לישנא", "מתני", "הכי", "רבי", "יוחנן", "וריש", "לקיש", "דאמרי", "תרוייהו", "במחלוקת", "שנויה", "ורבנן", "היא"]

def canAttribute (speaker view : Person) (alternate : Bool) :=
  view ≠ «rabbi-yehudah-b-ilai» ∨ (speaker = «rabbi-yochanan-b-napacha» ∧ alternate = false)
theorem changing (p : Person) :
    (canAttribute p «rabbi-yehudah-b-ilai» false ∧ ¬ canAttribute p «rabbi-yehudah-b-ilai» true) ↔ p = «rabbi-yochanan-b-napacha» := by
  simp [canAttribute]
theorem shared (v : Bool) : (canAttribute «rabbi-shimon-b-lakish» «rabbi-yehudah-b-ilai» v ↔ canAttribute «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» v) ↔ v = true := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  cases v <;> simp [canAttribute,h]
theorem names : words[7]? = some "יוחנן" ∧ words[9]? = some "לקיש" ∧
    words[11]? = some "תרוייהו" ∧ ¬ canAttribute «rabbi-shimon-b-lakish» «rabbi-yehudah-b-ilai» true ∧ ¬ canAttribute «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» true := by
  simp [words,canAttribute]

end Talmud.AttributionOfDispute
