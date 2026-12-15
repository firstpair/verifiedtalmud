import VerifiedTalmud.Catalog
/-! 19b:20. The flags mark that he showed her a husband’s affection and that he had relations with her. The Gemara reads “her husband” as one who became like a husband to her without consummation. “Both of them” became like youths who had not tasted intercourse: Palti and Michal, two people. -/
namespace Talmud.PaltiWalkedWeepingToBahurim
open Catalog

def words : List String := ["והכתיב", "(שמואל", "ב", "ג,", "טז)", "וילך", "אתה", "אישה", "שנעשה", "לה", "כאישה", "והכתיב", "(שמואל", "ב", "ג,", "טז)", "הלך", "ובכה", "על", "המצוה", "דאזיל", "מיניה", "עד", "בחורים", "שנעשו", "שניהם", "כבחורים", "שלא", "טעמו", "טעם", "ביאה"]

abbrev likeHusband (affection consummated : Bool) : Bool := affection && !consummated
abbrev likeYouths (palti michal : Nat) : Nat := palti + michal

theorem textualCase (a c : Bool) :
    ((words.drop 8).take 3 = ["שנעשה", "לה", "כאישה"]) ∧
    (likeHusband a c = true ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 24).take 3 = ["שנעשו", "שניהם", "כבחורים"]) ∧
    (a = 1 → b = 1 → likeYouths a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold likeYouths
  omega

end Talmud.PaltiWalkedWeepingToBahurim
