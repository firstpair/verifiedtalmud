import VerifiedTalmud.Catalog
/-! 40a:9–10, 40a:11. After the testimony agrees, compare substantive arguments for acquittal. The witness is silenced even in favor of the accused. The pupil cannot argue for conviction. On the initial day a ground for acquittal releases the accused. Otherwise deliberations continue in pairs overnight and the court reassembles the next morning. -/
namespace Talmud.CapitalCaseDeliberation
open Catalog

def paragraph9 : List String := ["ואח\"כ", "מכניסין", "את", "השני", "ובודקין", "אותו", "אם", "נמצאו", "דבריהם", "מכוונים", "פותחין", "בזכות", "אמר", "אחד", "מן", "העדים", "יש", "לי", "ללמד", "עליו", "זכות", "או", "אחד", "מן", "התלמידים", "יש", "לי", "ללמד", "עליו", "חובה", "משתקין", "אותו", "אמר", "אחד", "מן", "התלמידים", "יש", "לי", "ללמד", "עליו", "זכות", "מעלין", "אותו", "ומושיבין", "אותו", "ביניהם", "ולא", "היה", "יורד", "משם", "כל", "היום", "כולו"]
def paragraph10 : List String := ["אם", "יש", "ממש", "בדבריו", "שומעין", "לו", "ואפילו", "הוא", "אומר", "יש", "לי", "ללמד", "על", "עצמי", "זכות", "שומעין", "לו", "ובלבד", "שיש", "ממש", "בדבריו"]
def paragraph11 : List String := ["ואם", "מצאו", "לו", "זכות", "פטרוהו", "ואם", "לאו", "מעבירין", "אותו", "למחר", "ומזדווגין", "זוגות", "זוגות", "היו", "ממעטין", "ממאכל", "ולא", "היו", "שותין", "יין", "כל", "היום", "ונושאין", "ונותנין", "כל", "הלילה", "ולמחרת", "משכימין", "ובאין", "לב\"ד"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Speaker where
  | witness | pupil | defendant
  deriving DecidableEq
def heard (who : Speaker) (merit substance : Bool) :=
  (who != .witness) && merit && substance
def adjourn (acquit : Bool) (day : Nat) := if acquit then day else day+1

theorem heardForDefense (good solid : Bool) :
    ((words.drop 21).take 11 = ["או", "אחד", "מן", "התלמידים", "יש", "לי", "ללמד", "עליו", "חובה", "משתקין", "אותו"] ∧
     (words.drop 70).take 4 = ["ובלבד", "שיש", "ממש", "בדבריו"]) ∧
    (heard .pupil good solid = heard .defendant good solid ∧ heard .pupil good solid = (good && solid) ∧ heard .witness true solid = false) := by
  refine ⟨by decide, ?_⟩
  cases good <;> cases solid <;> decide

theorem overnight (d : Nat) :
    ((words.drop 79).take 5 = ["ואם", "לאו", "מעבירין", "אותו", "למחר"]) ∧
    (adjourn true d < adjourn false d ∧ adjourn false d = d + 1) := by
  refine ⟨by decide, ?_⟩
  simp [adjourn]

end Talmud.CapitalCaseDeliberation
