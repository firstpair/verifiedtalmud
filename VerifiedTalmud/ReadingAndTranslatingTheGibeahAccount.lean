import VerifiedTalmud.Catalog
/-! 25b:8. Distinguish withholding the public reading from withholding its translation. Translation here accompanies a reading. Test a possible restriction motivated by tribal honor. Benjamin denotes the tribe here. The text rejects withholding either part. -/
namespace Talmud.ReadingAndTranslatingTheGibeahAccount
open Catalog

def words : List String := ["מעשה", "פילגש", "בגבעה", "נקרא", "ומתרגם", "פשיטא", "מהו", "דתימא", "ליחוש", "לכבודו", "דבנימין", "קמ\"ל"]

abbrev public1524 (suppressReading suppressTranslation : Bool) := (!suppressReading, !suppressReading && !suppressTranslation)

theorem textualCase (r t : Bool) :
    ((words.drop 0).take 5 = ["מעשה", "פילגש", "בגבעה", "נקרא", "ומתרגם"]) ∧
    (public1524 r t = (true,true) ↔ r = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 8).take 4 = ["ליחוש", "לכבודו", "דבנימין", "קמ\"ל"]) ∧
    (public1524 false t = public1524 false false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReadingAndTranslatingTheGibeahAccount
