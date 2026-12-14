import VerifiedTalmud.Catalog
/-! 14a:3–4. The baraita speaks disjunctively: at the start, enough to wind around the pole (code 1); at the end, enough to wind around the scroll’s circumference (code 2). The baraita with equal margins speaks of a Torah scroll, which is rolled to its middle and has a pole at each end; other books are rolled from start to end on one pole. Rabbi Eliezer son of Rabbi Tzadok, written abbreviated, is not linked. -/
namespace Talmud.MarginsAndPolesOfTheScroll
open Catalog

def paragraph3 : List String := ["א\"ר", "נחמן", "בר", "יצחק", "לצדדין", "קתני"]
def paragraph4 : List String := ["רב", "אשי", "אמר", "כי", "תניא", "ההיא", "בספר", "תורה", "כדתניא", "כל", "הספרים", "נגללים", "מתחלתן", "לסופן", "וס\"ת", "נגלל", "לאמצעיתו", "ועושה", "לו", "עמוד", "אילך", "ואילך", "א\"ר", "אליעזר", "בר'", "צדוק", "כך", "היו", "כותבי", "ספרים", "שבירושלים", "עושין", "ספריהם"]

def words : List String := paragraph3 ++ paragraph4
abbrev margin (atStart : Bool) : Nat := if atStart then 1 else 2
abbrev poles (torahScroll : Bool) : Nat := if torahScroll then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["נחמן", "בר", "יצחק", "לצדדין"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 4 = ["רב", "אשי", "אמר", "כי"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 2 = ["לצדדין", "קתני"]) ∧
    (margin true = 1 ∧ margin false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 7 = ["נגלל", "לאמצעיתו", "ועושה", "לו", "עמוד", "אילך", "ואילך"]) ∧
    (poles true = 2 ∧ poles false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarginsAndPolesOfTheScroll
