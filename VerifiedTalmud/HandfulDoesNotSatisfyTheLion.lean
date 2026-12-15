import VerifiedTalmud.Catalog
/-! 16a:20–21. The flags mark Israel’s need for sustenance and its ability to sustain itself from within. A handful does not satisfy a lion and a pit is not filled from its own walls: the people cannot sustain themselves, so the king says to go out with the troops. The flags mark consulting the Sanhedrin and asking the Urim and Tummim. They took counsel with Ahithophel, consulted the Sanhedrin and asked the Urim and Tummim; Rav Yosef then asks which verse says so. Both consultations are required. -/
namespace Talmud.HandfulDoesNotSatisfyTheLion
open Catalog

def paragraph20 : List String := ["אמרו", "לו", "אדונינו", "המלך", "עמך", "ישראל", "צריכין", "לפרנסה", "אמר", "להן", "לכו", "והתפרנסו", "זה", "מזה", "אמרו", "לו", "אין", "הקומץ", "משביע", "את", "הארי", "ואין", "הבור", "מתמלא", "מחולייתו", "אמר", "להם", "לכו", "פשטו", "ידיכם", "בגדוד"]
def paragraph21 : List String := ["מיד", "יועצין", "באחיתופל", "ונמלכין", "בסנהדרין", "ושואלין", "באורים", "ותומים", "אמר", "רב", "יוסף", "מאי", "קרא"]

def words : List String := paragraph20 ++ paragraph21
abbrev goToWar (needSustenance selfSufficient : Bool) := needSustenance && !selfSufficient
abbrev warApproved (sanhedrin urim : Bool) := sanhedrin && urim

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 33).take 1 = ["באחיתופל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 40).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 9 = ["אין", "הקומץ", "משביע", "את", "הארי", "ואין", "הבור", "מתמלא", "מחולייתו"]) ∧
    (goToWar true false = true ∧ goToWar n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s u : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 5 = ["ונמלכין", "בסנהדרין", "ושואלין", "באורים", "ותומים"]) ∧
    (warApproved true true = true ∧ warApproved false u = false ∧ warApproved s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

end Talmud.HandfulDoesNotSatisfyTheLion
