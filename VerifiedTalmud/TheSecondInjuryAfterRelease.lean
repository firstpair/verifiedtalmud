import VerifiedTalmud.Catalog
/-! 42b:10. Separate the release for the tooth from compensation for the later eye injury. The first flag records payment to the injured person. Assume the former master retains the exclusive claim precisely when the first flag is false. Under the objection, a third party pays the master. A master holding the same claim against himself makes no external payment. The next paragraph questions whether the claim survives release. -/
namespace Talmud.TheSecondInjuryAfterRelease
open Catalog

def words : List String := ["ת\"ש", "הפיל", "את", "שינו", "וסימא", "את", "עינו", "יוצא", "בשינו", "ונותן", "דמי", "עינו", "ואי", "אמרת", "יש", "לו", "קנס", "וקנס", "לרבו", "השתא", "חבלי", "ביה", "אחריני", "יהבי", "ליה", "לרביה", "חבל", "ביה", "רביה", "גופיה", "יהיב", "ליה", "לדידיה"]

abbrev recipient1391 (retained masterCaused : Bool) := (!retained, retained && !masterCaused)

theorem textualCase (r : Bool) :
    ((words.drop 7).take 5 = ["יוצא", "בשינו", "ונותן", "דמי", "עינו"]) ∧
    (recipient1391 r true = (true,false) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 19).take 14 = ["השתא", "חבלי", "ביה", "אחריני", "יהבי", "ליה", "לרביה", "חבל", "ביה", "רביה", "גופיה", "יהיב", "ליה", "לדידיה"]) ∧
    (recipient1391 true false = (false,true) ∧ recipient1391 true true = (false,false) ∧ recipient1391 true true ≠ recipient1391 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSecondInjuryAfterRelease
