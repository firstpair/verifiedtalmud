import VerifiedTalmud.Catalog
/-! Shevuot 30a:11–12 and 30b:2–8. Distinguish a court's
directions from conduct after both parties are offered seats.
No conclusion here authorizes the attendant's conduct. -/
namespace Talmud.SeatingParity
open Catalog

def seating (p : Option Person) (a b : Prop) :=
  (a ↔ b) ∧ (a → p = some «rabbi-yehudah-b-ilai»)
def judgment (via : Person) (final judge a b : Prop) :=
  via = «rav-huna» ∧ seating (some «rabbi-yehudah-b-ilai») a b ∧ (final → judge ∧ ¬ a ∧ ¬ b)

theorem room (a b : Prop) :
    (seating (some «rabbi-yehudah-b-ilai») a b ∧ ¬ seating none a b) ↔ a ∧ b := by
  simp [seating]; grind

theorem symmetric (a b : Prop) :
    seating (some «rabbi-yehudah-b-ilai») a b ↔ seating (some «rabbi-yehudah-b-ilai») b a := by
  simp [seating,iff_comm]

theorem final (j a b : Prop) : judgment «rav-huna» True j a b ↔ j ∧ ¬ a ∧ ¬ b := by
  simp [judgment,seating]; grind

theorem lost_option (j a b : Prop) :
    (judgment «rav-huna» False j a b ∧ ¬ judgment «rav-huna» True j a b) ↔
      (a ↔ b) ∧ (¬ j ∨ a) := by
  rw [final]; simp [judgment,seating]; grind

def invitation (p : Person) (scholarOffered otherOffered : Prop) :=
  p = «rabbah-b-rav-huna» ∧ scholarOffered ∧ otherOffered

theorem choice (stays : Prop) :
    (invitation «rabbah-b-rav-huna» True True ∧ ¬ seating (some «rabbi-yehudah-b-ilai») True stays) ↔ ¬ stays := by
  simp [invitation,seating]

inductive Cause | accepts | declines | attendant deriving DecidableEq
def trial (judge litigant : Person) (c : Cause) :=
  judge = «rav-pappa» ∧ litigant = «rav-bar-sherevya» ∧ c = .attendant
def visible (c : Cause) := c = .accepts

theorem appearance (c : Cause) (h : trial «rav-pappa» «rav-bar-sherevya» c) :
    ¬ visible c ∧ (visible c ↔ visible .declines) ∧ c ≠ .declines := by
  simp [trial] at h; simp [visible,h]

theorem cannot_recover :
    ¬ ∃ f : Prop → Prop, ∀ c, f (visible c) ↔ trial «rav-pappa» «rav-bar-sherevya» c := by
  rintro ⟨f,h⟩
  have a := h .attendant
  have b := h .declines
  simp [visible,trial] at a b; contradiction

def suspect (p : Person) (early fixedStudy : Prop) :=
  p = «rabbah-b-rav-huna» ∧ early ∧ ¬ fixedStudy

theorem regular (early : Prop) :
    (suspect «rabbah-b-rav-huna» early False ∧ ¬ suspect «rabbah-b-rav-huna» early True) ↔ early := by
  simp [suspect]

end Talmud.SeatingParity
