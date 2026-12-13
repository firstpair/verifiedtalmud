import VerifiedTalmud.Catalog
/-! Pesachim 117a:11. DISPUTE: whom David addresses. MODEL:
two classes of wording, three readings. Restrict to the singular and
plural examples in this passage. -/
namespace Talmud.PsalmAudience
open Catalog

def personal (teacher subject : Person) (singular : Bool) :=
  subject = «king-david» ∧ (teacher = «rabbi-eliezer-b-hyrcanus» ∨ (teacher ≠ «rabbi-yehoshua-b-hananyah» ∧ singular = true))

def explained (teacher : Person) (singular individual : Bool) :=
  ((teacher = «rabbi-eliezer-b-hyrcanus» ∨ teacher = «rabbi-yehoshua-b-hananyah») ∧ (individual = true ↔ personal teacher «king-david» singular))

theorem self (s b : Bool) : explained «rabbi-eliezer-b-hyrcanus» s b ↔ b = true := by
  simp [explained,personal]

theorem publicReading (s b : Bool) : explained «rabbi-yehoshua-b-hananyah» s b ↔ b = false := by
  have n : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  cases b <;> simp [explained,personal,n]

theorem split (s : Bool) :
    (explained «rabbi-eliezer-b-hyrcanus» s s ↔ s = true) ∧ (explained «rabbi-yehoshua-b-hananyah» s s ↔ s = false) :=
  ⟨self _ _,publicReading _ _⟩

theorem noConstant (p : Person) : ¬∀ s, explained p s s := by
  intro h
  rcases (h true).1 with rfl|rfl
  · exact (by decide : false ≠ true) ((self _ _).mp (h false))
  · exact (by decide : true ≠ false) ((publicReading _ _).mp (h true))

end Talmud.PsalmAudience
