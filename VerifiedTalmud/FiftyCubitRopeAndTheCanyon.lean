import VerifiedTalmud.Catalog
/-! 57b:15–16. Only a rope of fifty cubits, no shorter and no longer, may be used. The first variable is the distance measured along the line, the second the depth of a canyon or height of a fence. One spans the obstacle and resumes measuring, so its depth is not counted. -/
namespace Talmud.FiftyCubitRopeAndTheCanyon
open Catalog

def paragraph15 : List String := ["מתני׳", "אין", "מודדין", "אלא", "בחבל", "של", "נ'", "אמה", "לא", "פחות", "ולא", "יותר", "ולא", "ימדוד", "אלא", "כנגד", "לבו"]
def paragraph16 : List String := ["היה", "מודד", "והגיע", "לגיא", "או", "לגדר", "מבליעו", "וחוזר", "למדתו", "הגיע", "להר", "מבליעו", "וחוזר", "למדתו"]

def words : List String := paragraph15 ++ paragraph16
abbrev ropeOk (len : Nat) : Bool := decide (len = 50)
abbrev measured (alongGround obstacleDepth : Nat) : Nat := alongGround

theorem textualCase  :
    ((words.drop 1).take 11 = ["אין", "מודדין", "אלא", "בחבל", "של", "נ'", "אמה", "לא", "פחות", "ולא", "יותר"]) ∧
    (ropeOk 50 = true ∧ ropeOk 49 = false ∧ ropeOk 51 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a g : Nat) :
    ((words.drop 17).take 9 = ["היה", "מודד", "והגיע", "לגיא", "או", "לגדר", "מבליעו", "וחוזר", "למדתו"]) ∧
    (measured a g = a ∧ measured a (g + 1) = measured a g) := by
  refine ⟨by decide, ?_⟩
  unfold measured
  omega

end Talmud.FiftyCubitRopeAndTheCanyon
