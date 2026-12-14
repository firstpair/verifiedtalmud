import VerifiedTalmud.Catalog
/-! 22b:9. A true flag means the oath also covers permitted foods. The objection is that one is already bound from Sinai. Without the inclusive wording the oath adds nothing in this model. -/
namespace Talmud.InclusiveOathScope
open Catalog

def words : List String := ["תא", "שמע", "שבועה", "שלא", "אוכל", "ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "חייב", "ור'", "שמעון", "פוטר", "והוינן", "בה", "אמאי", "חייב", "מושבע", "ועומד", "מהר", "סיני", "הוא", "רב", "ושמואל", "ור'", "יוחנן", "דאמרי", "בכולל", "דברים", "המותרין", "עם", "דברים", "האסורין"]

abbrev takesEffect (includesPermitted : Bool) := includesPermitted

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["שמעון"]) else
  if p = «rav» then decide ((words.drop 23).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 6 = ["בכולל", "דברים", "המותרין", "עם", "דברים", "האסורין"]) ∧
    (takesEffect p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["מושבע", "ועומד", "מהר", "סיני", "הוא"]) ∧
    (takesEffect false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InclusiveOathScope
