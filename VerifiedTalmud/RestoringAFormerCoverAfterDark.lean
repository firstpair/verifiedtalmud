import VerifiedTalmud.Catalog
/-! 51a:2. For a pot presently uncovered, restoration requires that a daytime covering was lost. A first covering does not qualify. The final alternatives concern preserving coolness in the separate jug case. -/
namespace Talmud.RestoringAFormerCoverAfterDark
open Catalog

def words : List String := ["מתני׳", "לא", "כסהו", "מבעוד", "יום", "לא", "יכסנו", "משתחשך", "כסהו", "ונתגלה", "מותר", "לכסותו", "ממלא", "את", "הקיתון", "ונותן", "לתחת", "הכר", "או", "תחת", "הכסת:"]

abbrev restore157 (prior lost : Bool) := prior && lost

theorem textualCase (p : Bool) :
    ((words.drop 1).take 7 = ["לא", "כסהו", "מבעוד", "יום", "לא", "יכסנו", "משתחשך"] ∧
     (words.drop 8).take 4 = ["כסהו", "ונתגלה", "מותר", "לכסותו"]) ∧
    (restore157 p true = p ∧ restore157 false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 12).take 9 = ["ממלא", "את", "הקיתון", "ונותן", "לתחת", "הכר", "או", "תחת", "הכסת:"]) ∧
    (words.drop (words.length - 5) = ["לתחת","הכר","או","תחת","הכסת:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestoringAFormerCoverAfterDark
