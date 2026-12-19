import VerifiedTalmud.Catalog
/-! 38b:19. Index the eleven days of the Mishnah starting at one. Passing the endpoint removes this particular basis for ritual presumption. Read with the three reasons on 39a:1, within the eleven-day case and without a separate source of impurity. The next clause about the expected date is outside this model. -/
namespace Talmud.ElevenDaysAndTheMissedExamination
open Catalog

def words : List String := ["מתני׳", "כל", "אחד", "עשר", "יום", "בחזקת", "טהרה"]

def context39ap1 : List String := ["ישבה", "לה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה"]
inductive Omission where
  | unwitting | prevented | deliberate
  deriving DecidableEq
def presumed (day : Nat) := 1 ≤ day ∧ day ≤ 11
def retained (day : Nat) (cause : Omission) :=
  (cause = .unwitting ∨ cause = .prevented ∨ cause = .deliberate) ∧ presumed day

theorem textualCase (n : Nat) :
    ((words.drop 1).take 6 = ["כל", "אחד", "עשר", "יום", "בחזקת", "טהרה"]) ∧
    (presumed (n+1) ↔ n < 11) := by
  refine ⟨by decide, ?_⟩
  unfold presumed
  omega

theorem consequence (d : Nat) (a b : Omission) :
    ((words.drop 1).take 6 = ["כל", "אחד", "עשר", "יום", "בחזקת", "טהרה"]) ∧
    (((context39ap1.drop 4).take 6 = ["שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה"]) ∧ (retained d a ↔ retained d b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [retained]

end Talmud.ElevenDaysAndTheMissedExamination
