import VerifiedTalmud.Catalog
/-! 27b:11. Require each participant in this proposed division to have joined beforehand. Hold other conditions fixed. Only the registration times are varied. The later division itself occurs on the Festival. -/
namespace Talmud.RegistrationBeforeTheFestival
open Catalog

def words : List String := ["מתני׳", "אין", "נמנין", "על", "הבהמה", "לכתחלה", "ביו\"ט", "אבל", "נמנין", "עליה", "מערב", "יום", "טוב", "ושוחטין", "ומחלקין", "ביניהם:"]

inductive Time where | eve | festival deriving DecidableEq
abbrev registered (t : Time) := t = .eve
abbrev mayDivide (x y : Time) := registered x ∧ registered y

theorem textualCase (t : Time) :
    ((words.drop 1).take 6 = ["אין", "נמנין", "על", "הבהמה", "לכתחלה", "ביו\"ט"] ∧
     (words.drop 7).take 6 = ["אבל", "נמנין", "עליה", "מערב", "יום", "טוב"]) ∧
    (mayDivide .eve t ↔ t = .eve) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (x y : Time) :
    ((words.drop 8).take 8 = ["נמנין", "עליה", "מערב", "יום", "טוב", "ושוחטין", "ומחלקין", "ביניהם:"]) ∧
    (mayDivide x y ↔ (x,y) = (Time.eve,Time.eve)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.RegistrationBeforeTheFestival
