import VerifiedTalmud.Catalog
/-! Avodah Zarah 72a:10–11. SOURCE: distinguish wording and panel
size. MODEL: support is a count of votes for one price. The later
objection to a second assessment concerns an unsupported claim of
expertise. Rankings below test only what the first votes can imply. -/
namespace Talmud.PricePanel
open Catalog

inductive Form | assessThree | stateThree | assessFour | stateFour
  deriving DecidableEq

def sufficient (form : Form) (votes : Nat) :=
  match form with
  | .assessThree => 2 ≤ votes ∧ votes ≤ 3
  | .stateThree => votes = 3
  | _ => votes = 4

theorem pivotal (n : Nat) :
    sufficient .assessThree n ∧ ¬ sufficient .stateThree n ↔ n=2 := by
  simp [sufficient]
  omega

theorem four (n : Nat) : sufficient .assessFour n ↔ sufficient .stateFour n := by
  rfl

theorem unique (a b : Nat) (h : a+b≤3) (s : sufficient .assessThree a) :
    ¬ sufficient .assessThree b := by
  simp [sufficient] at *
  omega

def holds (p : Person) (votes : Nat) (asked : Bool) :=
  sufficient .assessThree votes ∧ (p=«rav-huna-b-r-yehoshua» ∨ (p=«rav-pappa» ∧ asked=false))

theorem contest (n : Nat) (b : Bool) :
    (holds «rav-huna-b-r-yehoshua» n b ∧ ¬ holds «rav-pappa» n b) ↔ (n=2 ∨ n=3) ∧ b=true := by
  cases b <;> simp +decide [holds,sufficient] <;> omega

theorem notExpertise (n : Nat) (h : sufficient .assessThree n) :
    ∀ first : Nat, 0<first → ∃ low high, low<first ∧ first<high ∧
      holds «rav-huna-b-r-yehoshua» n true ∧ ¬ holds «rav-pappa» n true := by
  intro first f
  exact ⟨first-1,first+1,by omega,by omega,by simp +decide [holds,h]⟩

theorem undisputed (n : Nat) : holds «rav-huna-b-r-yehoshua» n false ↔ holds «rav-pappa» n false := by
  simp [holds]

end Talmud.PricePanel
