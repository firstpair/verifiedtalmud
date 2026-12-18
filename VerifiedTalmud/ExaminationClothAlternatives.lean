import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:17. Shmuel gives linen or clean soft wool as alternatives for an examination cloth.
MODEL: Limit the comparison to the two materials. Model only the cited textual suitability condition, without offering medical guidance.
-/
namespace Talmud.ExaminationClothAlternatives
open Catalog

def test (v : Person) (l c s : Prop) := v=«shmuel-(amora)» ∧ (l ∨ c ∧ s)

def attribution15 : List String := ["תא", "שמע", "ושל", "בית", "מונבז", "המלך", "היו", "עושין", "ג'", "דברים", "ומזכירין", "אותן", "לשבח", "היו", "משמשין", "מטותיהם", "ביום", "ובודקין", "מטותיהם", "במילא", "פרהבא", "ונוהגין", "טומאה", "וטהרה", "בשלגים", "קתני", "מיהא", "משמשין", "מטותיהן", "ביום"]
def attribution17 : List String := ["ובודקין", "מטותיהן", "במילא", "פרהבא", "מסייע", "ליה", "לשמואל", "דאמר", "שמואל", "אין", "בודקין", "את", "המטה", "אלא", "בפקולין", "או", "בצמר", "נקי", "ורך", "אמר", "רב", "היינו", "דכי", "הואי", "התם", "בערבי", "שבתות", "הוו", "אמרי", "מאן", "בעי", "פקולי", "בנהמא", "ולא", "ידענא", "מאי", "קאמרי"]

def participant (p : Person) : Bool :=
  if p = «munbaz» then decide ((attribution15.drop 4).take 2 = ["מונבז", "המלך"]) else
  if p = «rav» then decide ((attribution17.drop 19).take 2 = ["אמר", "רב"]) else
  false

theorem criterion (l c s : Prop) :
    (participant «munbaz» = true ∧
     participant «rav» = true) ∧
    (test «shmuel-(amora)» l c s ∧ ¬test «shmuel-(amora)» l False s ↔ ¬l ∧ c ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l c s : Prop) :
    (participant «munbaz» = true ∧
     participant «rav» = true) ∧
    ((test «shmuel-(amora)» l c (¬s) ∧ test «shmuel-(amora)» l c s) ↔ l) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ExaminationClothAlternatives
