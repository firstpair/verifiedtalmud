import VerifiedTalmud.Catalog
/-! 27a:4–5. The beds are set upright from the afternoon. He still may not sit until dark. The baraita says he overturns them all. The variable t counts the beds overturned. -/
namespace Talmud.BedsUprightBeforeSabbath
open Catalog

def paragraph4 : List String := ["ת\"ר", "מאימתי", "זוקפין", "את", "המטות", "בערב", "שבת", "מן", "המנחה", "ולמעלה", "אמר", "רבה", "בר", "הונא", "אף", "על", "פי", "כן", "אינו", "יושב", "עליה", "עד", "שתחשך", "ולמוצאי", "שבת", "אע\"פ", "שאין", "לו", "לישב", "אלא", "יום", "אחד", "חוזר", "וכופה"]
def paragraph5 : List String := ["תנו", "רבנן", "הכופה", "מטתו", "לא", "מטתו", "בלבד", "הוא", "כופה", "אלא", "כל", "מטות", "שיש", "לו", "בתוך", "ביתו", "הוא", "כופה", "ואפילו", "יש", "לו", "עשר", "מטות", "בעשרה", "מקומות", "כופה", "את", "כולן", "ואפילו", "חמשה", "אחין", "ומת", "אחד", "כולן", "כופין"]

def words : List String := paragraph4 ++ paragraph5
abbrev maySit (upright dark : Bool) := upright && dark

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 11).take 3 = ["רבה", "בר", "הונא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 18).take 5 = ["אינו", "יושב", "עליה", "עד", "שתחשך"]) ∧
    (maySit true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b t : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 55).take 7 = ["עשר", "מטות", "בעשרה", "מקומות", "כופה", "את", "כולן"]) ∧
    (b = 10 → t = b → t = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BedsUprightBeforeSabbath
