import VerifiedTalmud.Catalog
/-! 15a:18–19. Model the named categories in this teaching only. The second flag distinguishes reading Scripture from studying the listed oral material. The baraita lists the permissions for both activities before giving the exception. Discharge denotes the zav category, distinct here from seminal emission. -/
namespace Talmud.StudyAndTheHorebAnalogy
open Catalog

def paragraph18 : List String := ["מצורע", "מהו", "בדברי", "תורה", "ת\"ש", "(דברים", "ד,", "ט)", "והודעתם", "לבניך", "ולבני", "בניך", "יום", "אשר", "עמדת", "לפני", "ה'", "אלהיך", "בחורב", "מה", "להלן", "באימה", "וביראה", "וברתת", "ובזיעה"]
def paragraph19 : List String := ["מכאן", "אמרו", "הזבין", "והמצורעין", "ובועלי", "נדות", "מותרין", "לקרות", "בתורה", "ובנביאים", "ובכתובים", "ולשנות", "במדרש", "ובש\"ס", "בהלכות", "ובאגדות", "ובעלי", "קריין", "אסורין", "ש\"מ"]

def words : List String := paragraph18 ++ paragraph19
inductive Case1240 where
  | discharge | leprosy | intercourse | emission
  deriving DecidableEq
open Case1240
abbrev study1240 (condition : Case1240) (_written : Bool) := condition ≠ emission

theorem textualCase  :
    ((words.drop 0).take 4 = ["מצורע", "מהו", "בדברי", "תורה"] ∧
     (words.drop 25).take 11 = ["מכאן", "אמרו", "הזבין", "והמצורעין", "ובועלי", "נדות", "מותרין", "לקרות", "בתורה", "ובנביאים", "ובכתובים"]) ∧
    (study1240 leprosy true ∧ study1240 leprosy false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case1240) :
    ((words.drop 36).take 8 = ["ולשנות", "במדרש", "ובש\"ס", "בהלכות", "ובאגדות", "ובעלי", "קריין", "אסורין"]) ∧
    ((study1240 c true ↔ study1240 c false) ∧ (¬ study1240 c false ↔ c = emission)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StudyAndTheHorebAnalogy
