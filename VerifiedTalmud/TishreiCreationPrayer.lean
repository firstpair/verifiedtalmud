import VerifiedTalmud.Catalog
/-! 27a:15. A true flag denotes the view that the world was created in Tishrei. The model has only the opinion named and its denial. -/
namespace Talmud.TishreiCreationPrayer
open Catalog

def words : List String := ["שוה", "היובל", "לר\"ה", "לתקיעה", "ולברכות", "כו':", "א\"ר", "שמואל", "בר", "יצחק", "כמאן", "מצלינן", "האידנא", "זה", "היום", "תחלת", "מעשיך", "זכרון", "ליום", "ראשון", "כמאן", "כרבי", "אליעזר", "דאמר", "בתשרי", "נברא", "העולם"]

abbrev fits (tishrei : Bool) := tishrei

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 7 = ["כמאן", "כרבי", "אליעזר", "דאמר", "בתשרי", "נברא", "העולם"]) ∧
    (fits t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 7 = ["זה", "היום", "תחלת", "מעשיך", "זכרון", "ליום", "ראשון"]) ∧
    (¬ (fits t = true ∧ fits (!t) = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TishreiCreationPrayer
