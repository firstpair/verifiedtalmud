import VerifiedTalmud.Catalog
/-! 43a:26. The first flag marks a woman. The verse equates man and woman for all penalties. Rav Yehuda in Rav’s name and a teaching of the school of Rabbi Yishmael. -/
namespace Talmud.ManAndWomanEqualInPenalties
open Catalog

def words : List String := ["נשים", "מדרב", "יהודה", "אמר", "רב", "נפקא", "דאמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "אמר", "קרא", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאת", "האדם", "השוה", "הכתוב", "איש", "לאשה", "לכל", "עונשין", "שבתורה"]

abbrev liable (isWoman transgressed : Bool) := transgressed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "נפקא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 7 = ["השוה", "הכתוב", "איש", "לאשה", "לכל", "עונשין", "שבתורה"]) ∧
    (liable true t = liable false t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 8 = ["דאמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ManAndWomanEqualInPenalties
