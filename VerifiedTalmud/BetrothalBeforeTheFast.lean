import VerifiedTalmud.Catalog
/-! 43b:9. Compare only days in Av before the fast. On one reading betrothal is curtailed throughout that interval, on the other only in the week containing the fast. Assume the interval before that week is nonempty. The dispute permits Rabbi Yosei’s position to be tested on the stricter reading. A permission outside the fast week on one reading does not make it common ground. -/
namespace Talmud.BetrothalBeforeTheFast
open Catalog

def words : List String := ["אלא", "תנאי", "היא", "דתניא", "מראש", "חדש", "ועד", "התענית", "העם", "ממעטין", "מעסקיהן", "מלישא", "ומליתן", "מלבנות", "ולנטוע", "ומליארס", "ומלישא", "שבת", "שחל", "תשעה", "באב", "בתוכה", "אסור", "לספר", "ולכבס", "(ואסור", "ליארס)", "וי\"א", "כל", "החדש", "אסור"]

def context43bp3 : List String := ["אי", "הכי", "היינו", "ר'", "יהודה", "איכא", "בינייהו", "נשואה", "ליארס", "רבי", "יהודה", "סבר", "נשואה", "מותרת", "ליארס", "ורבי", "יוסי", "סבר", "נשואה", "אסורה", "ליארס"]
def limited (fromNewMonth fastWeek : Bool) := fromNewMonth || fastWeek
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context43bp3.drop 15).take 3 = ["ורבי", "יוסי", "סבר"]) else
  false

theorem textualCase (week : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 4 = ["מראש", "חדש", "ועד", "התענית"] ∧
     (words.drop 17).take 5 = ["שבת", "שחל", "תשעה", "באב", "בתוכה"]) ∧
    (limited true week ≠ limited false week ↔ week = false) := by
  refine ⟨by decide, ?_⟩
  cases week <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["אלא", "תנאי", "היא"]) ∧
    (limited true false = true ∧ limited false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalBeforeTheFast
