import VerifiedTalmud.Catalog
/-! 75a:7. Eliezer’s advance annulment leaves the first vow inactive under either view. The first component tracks that eventual state. The continuation on 75b supplies the second component. Another person can attach a vow to a momentarily effective vow but cannot attach it to one that never took effect. -/
namespace Talmud.ASecondVowAttachedToAnAnnulledVow
open Catalog

def words : List String := ["גמ׳", "איבעיא", "להו", "לר\"א", "מיחל", "חלין", "ובטלין", "או", "דלמא", "לא", "חלין", "כלל", "למאי", "נפקא", "מינה"]

abbrev vows127 (momentary attaches : Bool) := (false,momentary && attaches)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["לר\"א"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 9 = ["לר\"א", "מיחל", "חלין", "ובטלין", "או", "דלמא", "לא", "חלין", "כלל"]) ∧
    ((vows127 true a).1 = (vows127 false a).1 ∧ (vows127 true a).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    ((vows127 true a).2 ≠ (vows127 false a).2 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ASecondVowAttachedToAnAnnulledVow
