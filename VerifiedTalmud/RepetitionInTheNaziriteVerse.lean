import VerifiedTalmud.Catalog
/-! 10a:10. Model the narrow reading with no initial fault and the reply with an initial fault. Both recognize a fault in the case mentioned. Use one unit for each occurrence in the aligned interpretation. Repetition requires an earlier occurrence. -/
namespace Talmud.RepetitionInTheNaziriteVerse
open Catalog

def words : List String := ["והדין", "קרא", "בנזיר", "טמא", "כתיב", "משום", "דשנה", "בחטא", "הוא"]

abbrev count (broad impure : Bool) := broad.toNat + impure.toNat

theorem textualCase (b : Bool) :
    ((words.drop 0).take 5 = ["והדין", "קרא", "בנזיר", "טמא", "כתיב"]) ∧
    (0 < count b true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 5).take 4 = ["משום", "דשנה", "בחטא", "הוא"]) ∧
    (count b true = 2 ↔ 0 < count b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RepetitionInTheNaziriteVerse
