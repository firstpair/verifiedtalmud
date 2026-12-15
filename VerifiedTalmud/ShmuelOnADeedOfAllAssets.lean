import VerifiedTalmud.Catalog
/-! 151b:7. Shmuel permits retraction of the deathbed gift of all assets even after acquisition. The third flag tracks that act. The comprehensive gift is read as made in expectation of death. The model tests the stated ground after recovery without deciding other grounds for retraction. -/
namespace Talmud.ShmuelOnADeedOfAllAssets
open Catalog

def words : List String := ["א\"ל", "הכי", "אמר", "שמואל", "שכ\"מ", "שכתב", "כל", "נכסיו", "לאחרים", "אע\"פ", "שקנו", "מידו", "עמד", "חוזר", "בידוע", "שלא", "היה", "מצוה", "אלא", "מחמת", "מיתה"]

abbrev retractionGround (allAssets recovered : Bool) (_acquired : Bool) := allAssets && recovered

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 9 = ["שכתב", "כל", "נכסיו", "לאחרים", "אע\"פ", "שקנו", "מידו", "עמד", "חוזר"]) ∧
    (retractionGround true true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 7 = ["בידוע", "שלא", "היה", "מצוה", "אלא", "מחמת", "מיתה"]) ∧
    (retractionGround w true a = w ∧ retractionGround w true true = retractionGround w true false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.ShmuelOnADeedOfAllAssets
