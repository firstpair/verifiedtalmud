import VerifiedTalmud.Catalog
/-! 70b:3–4. A true flag marks one who vexes an agent of the sages. One who habitually disqualifies others is suspected of the same flaw. The objection is that suspicion does not license a public proclamation. -/
namespace Talmud.SuspectNotProclaim
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "מאי", "טעמא", "שמתיה", "מר", "לההוא", "גברא", "ציער", "שליחא", "דרבנן", "ונגדיה", "מר", "דרב", "מנגיד", "על", "מאן", "דמצער", "שלוחא", "דרבנן", "דעדיף", "מיניה", "עבדי", "ליה"]
def paragraph4 : List String := ["מאי", "טעמא", "אכריז", "מר", "עליה", "דעבדא", "הוא", "אמר", "ליה", "דרגיל", "דקרי", "אינשי", "עבדי", "ותני", "כל", "הפוסל", "פסול", "ואינו", "מדבר", "בשבחא", "לעולם", "ואמר", "שמואל", "במומו", "פוסל", "אימר", "דאמר", "שמואל", "למיחש", "ליה", "לאכרוזי", "עליה", "מי", "אמר"]

def words : List String := paragraph3 ++ paragraph4
abbrev lashed (vexedAgent : Bool) := vexedAgent
abbrev suspected (disqualifiesOthers : Bool) := disqualifiesOthers
abbrev proclaimed (suspect : Bool) := suspect && false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 2 = ["דרב", "מנגיד"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 3 = ["ואמר", "שמואל", "במומו"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["דרב", "מנגיד", "על", "מאן", "דמצער", "שלוחא", "דרבנן"]) ∧
    (lashed v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 9 = ["אימר", "דאמר", "שמואל", "למיחש", "ליה", "לאכרוזי", "עליה", "מי", "אמר"]) ∧
    ((suspected d = true ↔ d = true) ∧ proclaimed (suspected d) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SuspectNotProclaim
