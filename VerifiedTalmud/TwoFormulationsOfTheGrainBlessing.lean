import VerifiedTalmud.Catalog
/-! 37a:1. Rav and Shmuel give both formulations at 36b:19. Compare their combined five-species criterion with a hypothetical purity requirement. Compare only the five species with rice and millet. This reconstructs the position under discussion before the refutation. -/
namespace Talmud.TwoFormulationsOfTheGrainBlessing
open Catalog

def words : List String := ["קמ\"ל", "כל", "שיש", "בו", "ואי", "אשמעינן", "כל", "שיש", "בו", "הוה", "אמינא", "כל", "שיש", "בו", "חמשת", "המינים", "אין", "אבל", "אורז", "ודוחן", "לא", "משום", "דע\"י", "תערובת", "אבל", "איתיה", "בעיניה", "נימא", "אפילו", "אורז", "ודוחן", "נמי", "מברכין", "עליו", "בורא", "מיני", "מזונות", "קמ\"ל", "כל", "שהוא", "מחמשת", "המינים", "הוא", "דמברכין", "עליו", "בורא", "מיני", "מזונות", "לאפוקי", "אורז", "ודוחן", "דאפילו", "איתיה", "בעיניה", "לא", "מברכינן", "בורא", "מיני", "מזונות"]

def context36bp19 : List String := ["גופא", "רב", "ושמואל", "דאמרי", "תרוייהו", "כל", "שיש", "בו", "מחמשת", "המינין", "מברכין", "עליו", "בורא", "מיני", "מזונות", "ואיתמר", "נמי", "רב", "ושמואל", "דאמרי", "תרווייהו", "כל", "שהוא", "מחמשת", "המינין", "מברכין", "עליו", "בורא", "מיני", "מזונות"]
abbrev narrow2046 (five pure : Bool) := five && pure
abbrev broad2046 (five pure : Bool) := five || pure
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context36bp19.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context36bp19.drop 2).take 1 = ["ושמואל"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["קמ\"ל", "כל", "שיש", "בו"]) ∧
    (narrow2046 f p ≠ f ↔ f = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (f p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 48).take 11 = ["לאפוקי", "אורז", "ודוחן", "דאפילו", "איתיה", "בעיניה", "לא", "מברכינן", "בורא", "מיני", "מזונות"]) ∧
    (broad2046 f p ≠ f ↔ f = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.TwoFormulationsOfTheGrainBlessing
