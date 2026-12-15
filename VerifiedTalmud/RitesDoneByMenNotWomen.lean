import VerifiedTalmud.Catalog
/-! 36a:15–17. The mishna lists eight: placing hands, waving, bringing near, removing a handful, burning, pinching, receiving and sprinkling. “The sons of Israel” wave, not the daughters; but the meal offering of a sota and of a female nazirite are waved by the women themselves. The flag marks those two cases. -/
namespace Talmud.RitesDoneByMenNotWomen
open Catalog

def paragraph15 : List String := ["מתני׳", "הסמיכות", "והתנופות", "וההגשות", "והקמיצות", "והקטרות", "והמליקות", "והקבלות", "והזאות", "נוהגים", "באנשים", "ולא", "בנשים", "חוץ", "ממנחת", "סוטה", "ונזירה", "שהן", "מניפות"]
def paragraph16 : List String := ["גמ׳", "סמיכות", "דכתיב", "(ויקרא", "א,", "ב)", "דבר", "אל", "בני", "ישראל", "וסמך", "בני", "ישראל", "סומכים", "ואין", "בנות", "ישראל", "סומכות"]
def paragraph17 : List String := ["תנופות", "(ויקרא", "ז,", "כט-ל)", "דבר", "אל", "בני", "ישראל", "והניף", "בני", "ישראל", "מניפין", "ואין", "בנות", "ישראל", "מניפות"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev rites : List String := ["placing hands","waving","bringing near","handful","burning","pinching","receiving","sprinkling"]
abbrev waves (woman soteOrNazirite : Bool) : Bool := !woman || soteOrNazirite

theorem textualCase  :
    ((words.drop 1).take 12 = ["הסמיכות", "והתנופות", "וההגשות", "והקמיצות", "והקטרות", "והמליקות", "והקבלות", "והזאות", "נוהגים", "באנשים", "ולא", "בנשים"]) ∧
    (rites.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 45).take 8 = ["והניף", "בני", "ישראל", "מניפין", "ואין", "בנות", "ישראל", "מניפות"]) ∧
    (waves true s = s ∧ waves false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RitesDoneByMenNotWomen
