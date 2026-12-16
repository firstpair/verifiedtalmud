import VerifiedTalmud.Catalog
/-! 106b:17. The interpretation connects the Aramaic rendering to muḥlat. The two distinguishing practices concern hair growth and torn garments. Only the practices distinguishing these statuses are listed. Neither status has exactly one of the two in this comparison. -/
namespace Talmud.TheTranslationAndTheConfirmedStatus
open Catalog

def words : List String := ["כתיב", "התם", "(ויקרא", "כה,", "ל)", "לצמיתות", "ומתרגמינן", "לחלוטין", "ותנן", "אין", "בין", "מוסגר", "ומוחלט", "אלא", "פריעה", "ופרימה"]

abbrev differences360 (confirmed : Bool) := if confirmed then ["hair","garments"] else []

theorem textualCase  :
    ((words.drop 5).take 3 = ["לצמיתות", "ומתרגמינן", "לחלוטין"] ∧
     (words.drop 8).take 8 = ["ותנן", "אין", "בין", "מוסגר", "ומוחלט", "אלא", "פריעה", "ופרימה"]) ∧
    (differences360 true = ["hair","garments"] ∧ differences360 false = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 9).take 7 = ["אין", "בין", "מוסגר", "ומוחלט", "אלא", "פריעה", "ופרימה"]) ∧
    ((differences360 c).length ≠ 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTranslationAndTheConfirmedStatus
