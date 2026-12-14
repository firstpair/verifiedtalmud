import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:16–17. Each flag records whether the line is recited on that occasion. The answer limits the teaching to the remaining blessings. Following the second version, the line is recited on Rosh HaShana only if the world was created in Tishrei, and never on the Jubilee. -/
namespace Talmud.JubileeBlessingsObjection
open Catalog

def paragraph16 : List String := ["מתיב", "רב", "עינא", "שוה", "יובל", "לר\"ה", "לתקיעה", "ולברכות", "והא", "איכא", "זה", "היום", "תחלת", "מעשיך", "זכרון", "ליום", "ראשון", "דבר\"ה", "איתא", "וביובל", "ליתא", "כי", "קתני", "אשארא"]
def paragraph17 : List String := ["רב", "שישא", "בריה", "דרב", "אידי", "מתני", "הכי", "א\"ר", "שמואל", "בר", "יצחק", "הא", "דתנן", "שוה", "היובל", "לר\"ה", "לתקיעה", "ולברכות", "כמאן", "דלא", "כרבי", "אליעזר", "דאי", "רבי", "אליעזר", "כיון", "דאמר", "בתשרי", "נברא", "העולם", "הא", "איכא", "זה", "היום", "תחלת", "מעשיך", "זכרון", "ליום", "ראשון", "דבר\"ה", "איתא", "וביובל", "ליתא", "כי", "קתני", "אשארא:"]

def words : List String := paragraph16 ++ paragraph17
abbrev equalIn (rh jubilee : Bool) := rh == jubilee
abbrev lineSaidOnRH (createdInTishrei : Bool) := createdInTishrei

def inPassage (p : Person) : Bool :=
  if p = «rav-eina» then decide ((words.drop 2).take 1 = ["עינא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 25).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 32).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 44).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-eina» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "עינא", "שוה", "יובל"] ∧
     (words.drop 18).take 6 = ["איתא", "וביובל", "ליתא", "כי", "קתני", "אשארא"]) ∧
    (equalIn true j = false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-eina» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 4 = ["כמאן", "דלא", "כרבי", "אליעזר"]) ∧
    (equalIn (lineSaidOnRH t) false = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JubileeBlessingsObjection
