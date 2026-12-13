import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 76b:12–22 and 77a:1–5.
MODEL: Ordered times on a discrete grid, with the document dated and delivered
at the same point. Assume nonreturn or sunrise, as appropriate. Keep permission
to remarry distinct from retroactive effect and writing distinct from giving.
-/

namespace Talmud.DeliveryDates
open Catalog

/-- Two possible answers to Rabbi Elazar's question to a member of the court. -/
def permit (judge questioner : Person) (waitFull : Bool) (death term now : Nat) : Prop :=
  judge = «rabbi-yehudah-nesia-(i)» ∧ questioner = «rabbi-elazar-b-pedat» ∧
    death ≤ now ∧ (waitFull = true → term ≤ now)

theorem openInterval (d t n : Nat) :
    (permit «rabbi-yehudah-nesia-(i)» «rabbi-elazar-b-pedat» false d t n ∧
    ¬ permit «rabbi-yehudah-nesia-(i)» «rabbi-elazar-b-pedat» true d t n) ↔
    d ≤ n ∧ n < t := by
  simp [permit]
  omega

theorem eventualAgreement (d t n : Nat) (hd : d < t) (hn : t ≤ n) :
    ∀ w, permit «rabbi-yehudah-nesia-(i)» «rabbi-elazar-b-pedat» w d t n := by
  intro w
  exact ⟨rfl,rfl,by omega,fun _ => hn⟩

theorem testAtDeath (d t : Nat) (hd : d < t) (w : Bool) :
    permit «rabbi-yehudah-nesia-(i)» «rabbi-elazar-b-pedat» w d t d ↔ w = false := by
  cases w <;> simp [permit] <;> omega

inductive Clause | once | provided | bareIf

/-- In Abaye's sunrise comparison toggle acceptance of Rabbi Yose's date
    principle. Compare the effective time to death. -/
def valid (speaker dateReader : Person) (accept : Bool) (c : Clause) (issue rise death : Nat) : Prop :=
  speaker = «abaye» ∧ dateReader = «rabbi-yose-b-chalafta» ∧
  (match c with
    | .once => rise
    | .provided => issue
    | .bareIf => if accept then issue else rise) < death

theorem onlyContested (i r d : Nat) (hi : i < d) (hr : d < r) (c : Clause) :
    (valid «abaye» «rabbi-yose-b-chalafta» true c i r d ∧
      ¬ valid «abaye» «rabbi-yose-b-chalafta» false c i r d) ↔ c = .bareIf := by
  cases c <;> simp [valid,hi,Nat.not_lt.mpr (Nat.le_of_lt hr)]

theorem necessaryGap (i r d : Nat) :
    (valid «abaye» «rabbi-yose-b-chalafta» true .bareIf i r d ∧
      ¬ valid «abaye» «rabbi-yose-b-chalafta» false .bareIf i r d) ↔
    i < d ∧ d ≤ r := by
  simp [valid]

theorem equivalentForms (i r d : Nat) (b : Bool) :
    valid «abaye» «rabbi-yose-b-chalafta» b .provided i r d ↔
    valid «abaye» «rabbi-yose-b-chalafta» true .bareIf i r d := by
  simp [valid]

/-- Rav Ashi's reply to Rav Yeimar. Only the order with the condition
    last authorizes anticipatory writing on this reading of Rabbi Yose. -/
def ordered (reply teacher : Person) (last : Bool) (write give term : Nat) : Prop :=
  reply = «rav-ashi» ∧ teacher = «rabbi-yose-b-chalafta» ∧
  write ≤ give ∧ term ≤ give ∧ (last = true ∨ term ≤ write)

theorem preciseException (w g t : Nat) :
    (ordered «rav-ashi» «rabbi-yose-b-chalafta» true w g t ∧
    ¬ ordered «rav-ashi» «rabbi-yose-b-chalafta» false w g t) ↔
    w < t ∧ t ≤ g := by
  simp [ordered]
  omega

def generalization (asker reply teacher : Person) : Prop :=
  asker = «rav-yeimar» ∧ ∀ w g t, ordered reply teacher true w g t →
    ordered reply teacher false w g t

theorem counterexample :
    ¬ generalization «rav-yeimar» «rav-ashi» «rabbi-yose-b-chalafta» := by
  intro h
  have e := (preciseException 1 13 12).mpr (by decide)
  exact e.2 (h.2 _ _ _ e.1)

end Talmud.DeliveryDates
