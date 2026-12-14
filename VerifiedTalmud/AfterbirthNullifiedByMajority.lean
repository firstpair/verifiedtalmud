import VerifiedTalmud.Catalog
/-! 27b:9–10. The flag records that the other matter is the majority. Rabbi Yoḥanan says the two tannaim said one thing. The model compares the single shared condition. -/
namespace Talmud.AfterbirthNullifiedByMajority
open Catalog

def paragraph9 : List String := ["השתא", "דאמרת", "טעמא", "דרבי", "שמעון", "משום", "סופו", "כתחלתו", "גבי", "שליא", "מאי", "טעמא", "אמר", "רבי", "יוחנן", "משום", "בטול", "ברוב", "נגעו", "בה"]
def paragraph10 : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "רבי", "שמעון", "ור\"א", "בן", "יעקב", "אמרו", "דבר", "אחד", "רבי", "שמעון", "הא", "דאמרן", "רבי", "אליעזר", "דתניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "בהמה", "גסה", "ששפעה", "חררת", "דם", "הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה"]

def words : List String := paragraph9 ++ paragraph10
abbrev nullified (majorityOther : Bool) := majorityOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["משום", "בטול", "ברוב", "נגעו", "בה"]) ∧
    (nullified m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 11 = ["בהמה", "גסה", "ששפעה", "חררת", "דם", "הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה"]) ∧
    (a = b → nullified a = nullified b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AfterbirthNullifiedByMajority
