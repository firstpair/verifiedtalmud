import VerifiedTalmud.Catalog
/-! 64a:5–6. Daughters of Israelites are a ritual bath for ḥalalim: on his view (first flag) she is not disqualified, whoever she married. Rabbi Akiva holds betrothal does not take effect with those forbidden by a prohibition; the first flag marks such a prohibition. -/
namespace Talmud.DaughtersOfIsraelForHalalim
open Catalog

def paragraph5 : List String := ["הא", "לא", "קשיא", "כרבי", "דוסתאי", "בן", "יהודה", "דאמר", "בנות", "ישראל", "מקוה", "טהרה", "לחללין"]
def paragraph6 : List String := ["והרי", "בידו", "להשיאה", "לממזר", "כרבי", "עקיבא", "דאמר", "אין", "קדושין", "תופסין", "בחייבי", "לאוין"]

def words : List String := paragraph5 ++ paragraph6
abbrev disqualifiedByHalal (dostaiView marriedHalal : Bool) := marriedHalal && !dostaiView
abbrev betrothalTakes (lavViolation akivaView : Bool) := !(lavViolation && akivaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-yehuda» then decide ((words.drop 4).take 3 = ["דוסתאי", "בן", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 3 = ["עקיבא", "דאמר", "אין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-dostai-b-yehuda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 5 = ["בנות", "ישראל", "מקוה", "טהרה", "לחללין"]) ∧
    (disqualifiedByHalal true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-dostai-b-yehuda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 5 = ["אין", "קדושין", "תופסין", "בחייבי", "לאוין"]) ∧
    (betrothalTakes l true = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DaughtersOfIsraelForHalalim
