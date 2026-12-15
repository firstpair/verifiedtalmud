import VerifiedTalmud.Catalog
/-! 34a:2. The witness offers a reason to acquit. The predicate records the two refusals in this baraita alone, leaving other combinations undecided. They refuse a student’s argument for liability. The two reported refusals concern opposite directions of argument. -/
namespace Talmud.WitnessForAcquittalAndStudentForLiability
open Catalog

def words : List String := ["ורבנן", "האי", "למות", "מאי", "דרשי", "ביה", "מוקמי", "ליה", "באחד", "מן", "התלמידים", "כדתניא", "אמר", "אחד", "מן", "העדים", "יש", "לי", "ללמד", "עליו", "זכות", "מניין", "שאין", "שומעין", "לו", "ת\"ל", "עד", "אחד", "לא", "יענה", "מניין", "לאחד", "מן", "התלמידים", "שאמר", "יש", "לי", "ללמד", "עליו", "חובה", "מניין", "שאין", "שומעין", "לו", "ת\"ל", "אחד", "לא", "יענה", "בנפש", "למות:"]

abbrev barredHere (student arguesLiability : Bool) := student == arguesLiability

theorem textualCase  :
    ((words.drop 12).take 9 = ["אמר", "אחד", "מן", "העדים", "יש", "לי", "ללמד", "עליו", "זכות"] ∧
     (words.drop 22).take 3 = ["שאין", "שומעין", "לו"]) ∧
    (barredHere false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 9 = ["לאחד", "מן", "התלמידים", "שאמר", "יש", "לי", "ללמד", "עליו", "חובה"] ∧
     (words.drop 45).take 5 = ["אחד", "לא", "יענה", "בנפש", "למות:"]) ∧
    (barredHere true true = true ∧ barredHere false false = barredHere true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessForAcquittalAndStudentForLiability
