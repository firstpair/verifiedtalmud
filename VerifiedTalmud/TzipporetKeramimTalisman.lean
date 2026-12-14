import VerifiedTalmud.Catalog
/-! 90b:4. The right half is eaten at once; the left half only once he has studied as much as he wants. The first flag marks the right half, the second the end of study. The left half, sealed in a copper tube, hangs on the left arm, by the verse “a wise heart to his right and a foolish heart to his left.” The first flag marks the left half, the second the left arm. -/
namespace Talmud.TzipporetKeramimTalisman
open Catalog

def words : List String := ["ציפורת", "כרמים", "בין", "חיה", "בין", "מתה", "כל", "שהוא:", "מאי", "ציפורת", "כרמים", "אמר", "רב", "פליא", "ביארי", "אמר", "אביי", "ומשתכח", "בדיקלא", "דחד", "נבארא", "ועבדי", "לה", "לחוכמא", "אכיל", "ליה", "לפלגא", "דימיני'", "ופלגא", "דשמאליה", "רמי", "לה", "בגובתא", "דנחשא", "וחתים", "לה", "בשיתין", "גושפנקי", "ותלי", "לה", "באיברא", "דשמאלא", "וסימניך", "(קהלת", "י,", "ב)", "לב", "חכם", "לימינו", "ולב", "כסיל", "לשמאלו", "וחכים", "כמה", "דבעי", "וגמר", "כמה", "דבעי", "ואכיל", "ליה", "לאידך", "פלגא", "דאי", "לא", "מיעקר", "תלמודו:"]

abbrev eatenNow (rightHalf finishedStudying : Bool) := rightHalf || finishedStudying
abbrev hungOnArm (leftHalf leftArm : Bool) := leftHalf && leftArm

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "פליא"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 58).take 4 = ["ואכיל", "ליה", "לאידך", "פלגא"]) ∧
    (eatenNow false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["ותלי", "לה", "באיברא", "דשמאלא"]) ∧
    (hungOnArm true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TzipporetKeramimTalisman
