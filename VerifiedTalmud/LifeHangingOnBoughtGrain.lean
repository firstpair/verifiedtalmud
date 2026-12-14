import VerifiedTalmud.Catalog
/-! 103b:21–22. The first flag marks one who buys grain each year for the next; the second marks one who holds stores for years. Rabbi Ḥanin (רבי חנין) is not named: the catalog’s rebbi-hanin is given as רב חנין, so the identification is left open. Rabbi Beivai, the silent speaker, is named only in the English. The first flag marks grain of one’s own, the second marks buying from week to week. The last clause of the verse is the man with neither, who relies on the baker. -/
namespace Talmud.LifeHangingOnBoughtGrain
open Catalog

def paragraph21 : List String := ["אישתיק", "אמר", "ליה", "ר'", "זריקא", "מאי", "טעמא", "לא", "קא", "מהדר", "מר", "אמר", "ליה", "היכי", "אהדר", "ליה", "דאמר", "רבי", "חנין", "(דברים", "כח,", "סו)", "והיו", "חייך", "תלואים", "לך", "מנגד", "זה", "הלוקח", "תבואה", "משנה", "לשנה"]
def paragraph22 : List String := ["ופחדת", "לילה", "ויומם", "זה", "הלוקח", "תבואה", "מערב", "שבת", "לערב", "שבת", "ואל", "תאמן", "בחייך", "זה", "הסומך", "על", "הפלטר"]

def words : List String := paragraph21 ++ paragraph22
abbrev hangsInDoubt (buysYearToYear storedForYears : Bool) := buysYearToYear && !storedForYears
abbrev noAssurance (ownGrain buysWeekly : Bool) := !ownGrain && !buysWeekly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 1).take 4 = ["אמר", "ליה", "ר'", "זריקא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     (words.drop 27).take 5 = ["זה", "הלוקח", "תבואה", "משנה", "לשנה"]) ∧
    (hangsInDoubt true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     (words.drop 42).take 7 = ["ואל", "תאמן", "בחייך", "זה", "הסומך", "על", "הפלטר"]) ∧
    (noAssurance false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LifeHangingOnBoughtGrain
