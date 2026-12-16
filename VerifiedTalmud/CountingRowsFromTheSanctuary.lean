import VerifiedTalmud.Catalog
/-! 43b:17–18. The row is counted from the Sanctuary entrance outside. Within the interval of exclusion, keeping the attendant present requires an exterior position. Compare the six words after the citation marker in the objection with those following the introductory formula of the baraita. -/
namespace Talmud.CountingRowsFromTheSanctuary
open Catalog

def paragraph17 : List String := ["גמ׳", "והכתיב", "(ויקרא", "טז,", "יז)", "וכל", "אדם", "לא", "יהיה", "באהל", "מועד", "אמר", "רב", "יהודה", "תני", "של", "היכל"]
def paragraph18 : List String := ["תנו", "רבנן", "וכל", "אדם", "לא", "יהיה", "באהל", "מועד"]

def words : List String := paragraph17 ++ paragraph18
abbrev compatible109 (present inside : Bool) := !(present && inside)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["וכל", "אדם", "לא", "יהיה", "באהל", "מועד"] ∧
     (words.drop 11).take 6 = ["אמר", "רב", "יהודה", "תני", "של", "היכל"]) ∧
    (compatible109 true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["וכל", "אדם", "לא", "יהיה", "באהל", "מועד"] ∧
     (words.drop 17).take 8 = ["תנו", "רבנן", "וכל", "אדם", "לא", "יהיה", "באהל", "מועד"]) ∧
    ((paragraph17.drop 5).take 6 = paragraph18.drop 2 ∧ paragraph18.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingRowsFromTheSanctuary
