import VerifiedTalmud.Catalog
/-! 8a:9–10. Rabbi Ḥanina reads it as finding a wife, after Proverbs 18:22; the flag says whether the verse is matza. Motzeh recalls Ecclesiastes 7:26, more bitter than death, so it is not the good verse. -/
namespace Talmud.MatzaOrMotzeh
open Catalog

def paragraph9 : List String := ["(תהלים", "לב,", "ו)", "על", "זאת", "יתפלל", "כל", "חסיד", "אליך", "לעת", "מצא", "אמר", "ר'", "חנינא", "לעת", "מצא", "זו", "אשה", "שנא'", "(משלי", "יח,", "כב)", "מצא", "אשה", "מצא", "טוב"]
def paragraph10 : List String := ["במערבא", "כי", "נסיב", "אינש", "אתתא", "אמרי", "ליה", "הכי", "מצא", "או", "מוצא", "מצא", "דכתיב", "מצא", "אשה", "מצא", "טוב", "ויפק", "רצון", "מה'", "מוצא", "דכתיב", "(קהלת", "ז,", "כו)", "ומוצא", "אני", "מר", "ממות", "את", "האשה", "וגו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev good2350 (matza : Bool) : Bool := matza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 3 = ["אמר", "ר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 11).take 7 = ["אמר", "ר'", "חנינא", "לעת", "מצא", "זו", "אשה"]) ∧
    (good2350 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 34).take 3 = ["מצא", "או", "מוצא"]) ∧
    (good2350 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzaOrMotzeh
