import VerifiedTalmud.Catalog

namespace Talmud.PriorSight
open Catalog

/- SOURCE: Jerusalem Makkot 2:5:3. Rabbi Abba cites Rabbi
Yehuda on never having seen light, and draws the converse for
someone who once did. Rabbi Hanina son of Rabbi Hillel raises
the dark-house case. Rabbi Meir and Rabbi Yehuda read בלא ראות
differently in the separate discussion of inclusion.

MODELING: test only the visual-history condition for the
communal Shema role. Distinguish ever seeing, capacity now,
and current illumination. A dark room alone implies nothing
about prior experience. Leave the rhetorical force of that
question open. No general claim about personal obligations. -/
structure Case where
  prior : Prop
  able : Prop
  lit : Prop

def now (c : Case) := c.able ∧ c.lit
def passes (p : Person) (c : Case) :=
  p = «rabbi-yehudah-b-ilai» ∧ (c.prior ∨ now c)

def darkCase (p : Person) (c : Case) :=
  p = «hanina-son-of-rabbi-hillel» ∧ ¬ c.lit

theorem separates_now (c : Case) :
    (passes «rabbi-yehudah-b-ilai» c ∧ ¬ now c) ↔
      c.prior ∧ (c.able → ¬ c.lit) := by
  simp [passes,now]
  grind

theorem darkness_reduces_to_history (c : Case)
    (h : darkCase «hanina-son-of-rabbi-hillel» c) :
    passes «rabbi-yehudah-b-ilai» c ↔ c.prior := by
  simp [passes,now,h.2]

theorem no_current_classifier :
    ¬ ∃ rule : Prop → Prop → Prop, ∀ c,
      darkCase «hanina-son-of-rabbi-hillel» c →
        (passes «rabbi-yehudah-b-ilai» c ↔ rule c.able c.lit) := by
  rintro ⟨f,h⟩
  have a := h ⟨True,False,False⟩ ⟨rfl,id⟩
  have b := h ⟨False,False,False⟩ ⟨rfl,id⟩
  simp [passes,now] at a b
  exact b a

def includesBlind (p : Person) (answer : Prop) :=
  (p = «rabbi-meir» ∧ answer) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ ¬ answer)

theorem conflicting_readings (x y : Prop)
    (m : includesBlind «rabbi-meir» x) (j : includesBlind «rabbi-yehudah-b-ilai» y) :
    ¬ (x ↔ y) := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [includesBlind,ne,Ne.symm ne] at m j
  exact fun h => j (h.mp m)

theorem different_questions (c : Case) (blind : ¬ c.able) (x : Prop)
    (j : includesBlind «rabbi-yehudah-b-ilai» x) :
    (passes «rabbi-yehudah-b-ilai» c ↔ x) ↔ ¬ c.prior := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [includesBlind,ne] at j
  simp [passes,now,blind,j]

end Talmud.PriorSight
