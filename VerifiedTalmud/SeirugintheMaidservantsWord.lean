import VerifiedTalmud.Catalog
/-! 18a:25–26. They heard the maidservant of Rabbi’s house (Rabbi Yehuda HaNasi) tell the Sages entering in groups to stop entering seirugin, at intervals. The flags mark reading at intervals and completing the reading: one who reads the Megilla at intervals has fulfilled the obligation if the reading is complete. Seirugin (at intervals) and ḥalogelogot (purslane) each count once, two in all. -/
namespace Talmud.SeirugintheMaidservantsWord
open Catalog

def paragraph25 : List String := ["קראה", "סירוגין", "יצא", "וכו':", "לא", "הוו", "ידעי", "רבנן", "מאי", "סירוגין", "שמעוה", "לאמתא", "דבי", "רבי", "דקאמרה", "להו", "לרבנן", "דהוי", "עיילי", "פסקי", "פסקי", "לבי", "רבי", "עד", "מתי", "אתם", "נכנסין", "סירוגין", "סירוגין"]
def paragraph26 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "חלוגלוגות", "שמעוה", "לאמתא", "דבי", "רבי", "דאמרה", "ליה", "לההוא", "גברא", "דהוה", "קא", "מבדר", "פרפחיני", "עד", "מתי", "אתה", "מפזר", "חלוגלוגך"]

def words : List String := paragraph25 ++ paragraph26
abbrev fulfilled (atIntervals complete : Bool) : Bool := complete && (atIntervals || !atIntervals)
abbrev wordsLearned (a b : Nat) : Nat := a + b
abbrev household : Person := «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 5 = ["שמעוה", "לאמתא", "דבי", "רבי", "דקאמרה"]) ∧
    (household = «rabi» ∧ fulfilled true true = true ∧ fulfilled true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 4 = ["מאי", "חלוגלוגות", "שמעוה", "לאמתא"]) ∧
    (a = 1 → b = 1 → wordsLearned a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold wordsLearned
  omega

end Talmud.SeirugintheMaidservantsWord
