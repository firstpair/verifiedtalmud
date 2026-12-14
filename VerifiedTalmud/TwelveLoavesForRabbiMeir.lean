import VerifiedTalmud.Catalog
/-! 76a:16–17. Rabbi Meir says all come as twelve, against the ten of Rabbi Yehuda. The flag marks Rabbi Meir’s view. If something learned by verbal analogy teaches again, he learns from the High Priest’s griddle cakes; otherwise from the shewbread, consecrated from consecrated. Both give twelve. -/
namespace Talmud.TwelveLoavesForRabbiMeir
open Catalog

def paragraph16 : List String := ["רבי", "מאיר", "אומר", "כולן", "באות", "שתים", "עשרה", "מאי", "קסבר", "אי", "סבירא", "ליה", "דדבר", "הלמד", "בגזירה", "שוה", "חוזר", "ומלמד", "בבנין", "אב", "יליף", "מחביתי", "דכהן", "גדול", "דהני", "נפישן"]
def paragraph17 : List String := ["אי", "סבירא", "ליה", "דדבר", "הלמד", "בגזירה", "שוה", "אינו", "חוזר", "ומלמד", "בבנין", "אב", "יליף", "מלחם", "הפנים", "הקדש", "מהקדש", "עדיף", "ליה:"]

def words : List String := paragraph16 ++ paragraph17
abbrev loaves (meir : Bool) : Nat := if meir then 12 else 10
abbrev meirSource (learnedTeachesAgain : Bool) (griddle shewbread : Nat) : Nat := if learnedTeachesAgain then griddle else shewbread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["רבי", "מאיר", "אומר", "כולן", "באות", "שתים", "עשרה"]) ∧
    (loaves true = 12 ∧ loaves false = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 3 = ["הקדש", "מהקדש", "עדיף"]) ∧
    (meirSource b 12 12 = 12) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwelveLoavesForRabbiMeir
