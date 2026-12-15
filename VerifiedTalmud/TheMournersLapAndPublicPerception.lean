import VerifiedTalmud.Catalog
/-! 26b:22. Treat the behavior Rav Pappa reports as the first step of a possible sequence. The model addresses this route alone. Assume the action occurs and distinguish laughter from its being observed. Model exposure to criticism without asserting certainty. -/
namespace Talmud.TheMournersLapAndPublicPerception
open Catalog

def words : List String := ["ואמר", "רב", "פפא", "תנא", "באבל", "רבתי", "אבל", "לא", "יניח", "תינוק", "בתוך", "חיקו", "מפני", "שמביאו", "לידי", "שחוק", "ונמצא", "מתגנה", "על", "הבריות:"]

abbrev publicRisk (lap laughter visible : Bool) := lap && laughter && visible

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (l v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["ואמר", "רב", "פפא"] ∧
     (words.drop 6).take 6 = ["אבל", "לא", "יניח", "תינוק", "בתוך", "חיקו"] ∧
     (words.drop 12).take 4 = ["מפני", "שמביאו", "לידי", "שחוק"]) ∧
    (publicRisk false l v = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

theorem consequence (l v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 4 = ["ונמצא", "מתגנה", "על", "הבריות:"]) ∧
    (publicRisk true l v = true ↔ l = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.TheMournersLapAndPublicPerception
