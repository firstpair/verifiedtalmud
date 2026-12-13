import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:4:2. Judah son of Hiyya permits the upper-floor ladder.
MODEL: compare the correction read by Hiyya's reciter, following
notes 132–134. The equipment class need not match the destination.
-/
namespace Talmud.LadderPurpose
open Catalog

def corrected (host : Person) (light : Prop) :=
  host = «rabbi-chiyya» ∧ light

def initial (speaker : Person) (upper allowed : Prop) :=
  speaker = «yehudah-b-hiyya» ∧ (upper → allowed)

theorem conflict (upper : Prop) :
    (∀ decision, initial «yehudah-b-hiyya» upper decision →
      ¬(decision ↔ corrected «rabbi-chiyya» (¬upper))) ↔ upper := by
  constructor
  · intro h
    by_cases a : upper
    · exact a
    · exact False.elim (h True ⟨rfl,fun _ => trivial⟩ (iff_of_true trivial ⟨rfl,a⟩))
  · unfold initial corrected
    grind

theorem destinationInsufficient :
    ¬∃ test : Prop → Prop, ∀ destination light,
      test destination ↔ corrected «rabbi-chiyya» light := by
  rintro ⟨f,h⟩
  have pos := h True True
  have neg := h True False
  simp [corrected] at pos neg
  exact neg pos

theorem swap (light dovecote : Prop) :
    ¬(corrected «rabbi-chiyya» light ↔ dovecote) ↔ (light ↔ ¬dovecote) := by
  simp [corrected]
  grind

end Talmud.LadderPurpose
