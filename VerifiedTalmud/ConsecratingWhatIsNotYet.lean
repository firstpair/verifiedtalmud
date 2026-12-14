import VerifiedTalmud.Catalog
/-! 58b:10–11. A person does not speak for naught, so his words are reread to take effect; the first flag marks the literal words’ validity, the second the rereading. He rules she is betrothed though the betrothal concerns what is not yet possible; the first flag marks his view. -/
namespace Talmud.ConsecratingWhatIsNotYet
open Catalog

def paragraph10 : List String := ["והא", "לא", "אמר", "לה", "הכי", "כיון", "דשמעינן", "ליה", "לר\"מ", "דאמר", "אין", "אדם", "מוציא", "דבריו", "לבטלה", "נעשה", "כאומר", "לה", "יקדשו", "ידיך", "לעושיהם"]
def paragraph11 : List String := ["וסבר", "רבי", "מאיר", "אין", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "והתניא", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "או", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "או", "שתמות", "אחותיך", "או", "לאחר", "שיחלוץ", "ליך", "יבמיך", "רבי", "מאיר", "אומר", "מקודשת"]

def words : List String := paragraph10 ++ paragraph11
abbrev effective (literalValid reread : Bool) := literalValid || reread
abbrev betrothed (meirView notYetPossible : Bool) := meirView || !notYetPossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 4 = ["מאיר", "אין", "אדם", "מקדיש"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 5 = ["אין", "אדם", "מוציא", "דבריו", "לבטלה"]) ∧
    (effective l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 58).take 4 = ["רבי", "מאיר", "אומר", "מקודשת"]) ∧
    (betrothed true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ConsecratingWhatIsNotYet
