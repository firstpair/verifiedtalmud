import VerifiedTalmud.Catalog

/-! Kiddushin 31a:4–5 and 32a:14. A request for water occurs in
two different conflicts. MODEL: whether the other party is also
bound to the competing duty. A tie means absence of precedence.
Only Rabbi Yehoshua receives the divorce follow-up. -/
namespace Talmud.WaterRequests
open Catalog

inductive Choice where | serveFather | equalClaims | performOther
  deriving DecidableEq
open Choice

def parents (speaker : Person) (married : Bool) (priority : Choice) :=
  ((speaker = «rabbi-eliezer-b-hyrcanus» ∨ speaker = «rabbi-yehoshua-b-hananyah») ∧
    married ∧ priority = serveFather) ∨
  (speaker = «rabbi-yehoshua-b-hananyah» ∧ married = false ∧ priority = equalClaims)

theorem common (m : Bool) (c : Choice) :
    (parents «rabbi-eliezer-b-hyrcanus» m c ∧ parents «rabbi-yehoshua-b-hananyah» m c) ↔
    m = true ∧ c = serveFather := by
  simp [parents,show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide]
  <;> grind

theorem reply (m : Bool) (c : Choice) :
    parents «rabbi-yehoshua-b-hananyah» m c ↔ c = if m then serveFather else equalClaims := by
  cases m <;> simp [parents]

theorem no_answer (c : Choice) :
    ¬ parents «rabbi-eliezer-b-hyrcanus» false c := by
  simp [parents, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide]

-- One other person able to complete the competing task suffices.
-- Model the first statement without the qualification supplied by Isi.
def duties (speaker : Person) (helpers : Nat) (c : Choice) :=
  (speaker = «rebbi-eleazar-b-matthias» ∧ c = performOther) ∨
  ((speaker = «issi-b-yehudah» ∨ speaker = «rav-matenah») ∧
    c = if helpers = 0 then performOther else serveFather)

theorem shared_priority (n : Nat) (c : Choice) :
    (duties «rebbi-eleazar-b-matthias» n c ∧ duties «issi-b-yehudah» n c) ↔
      n = 0 ∧ c = performOther := by
  have a : «rebbi-eleazar-b-matthias» ≠ «issi-b-yehudah» := by decide
  have b : «rebbi-eleazar-b-matthias» ≠ «rav-matenah» := by decide
  by_cases h : n = 0 <;> simp [duties,a,b,Ne.symm a,h] <;> grind

theorem delegation (n : Nat) :
    duties «issi-b-yehudah» n serveFather ↔ 0 < n := by
  by_cases h : n = 0 <;> simp [duties,h] <;> omega

theorem adopted (n : Nat) (c : Choice) :
    duties «rav-matenah» n c ↔ duties «issi-b-yehudah» n c := by
  simp [duties, show «rav-matenah» ≠ «rebbi-eleazar-b-matthias» by decide,
    show «issi-b-yehudah» ≠ «rebbi-eleazar-b-matthias» by decide]

theorem saturation (n k : Nat) :
    (∀ c, duties «rav-matenah» n c ↔ duties «rav-matenah» k c) ↔ (n = 0 ↔ k = 0) := by
  constructor
  · intro h
    have e := h serveFather
    simp only [adopted,delegation] at e
    omega
  · intro h c
    simp only [duties,h]

theorem agrees_across_questions (m : Bool) (n : Nat) :
    (∃ c, parents «rabbi-yehoshua-b-hananyah» m c ∧ duties «rav-matenah» n c) ↔
    m = true ∧ 0 < n := by
  simp only [reply,adopted]
  cases m <;> cases n <;> simp [duties,show «issi-b-yehudah» ≠ «rebbi-eleazar-b-matthias» by decide]

end Talmud.WaterRequests
