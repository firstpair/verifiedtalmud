import VerifiedTalmud.Catalog

namespace Talmud.GleaningDoubt
open Catalog

/- SOURCE: Jerusalem Peah 4:7:1,4–6. Separate uncertainty about a
particular gleaning from uncertainty whether harvesting preceded
conversion. MODELING: Compare rules about doubts alone. The
alternative reconstructions of Meir's reply stay distinct. -/

def layers (authority : Person) (upper lower : Nat) :=
  if authority = «rabbi-meir» then upper + lower else upper

theorem extra (u l : Nat) : layers «rabbi-meir» u l - u = l := by
  simp [layers]

inductive Time where | before | uncertain | after deriving DecidableEq

def convert (authority : Person) (t : Time) :=
  t = .after ∨ (t = .uncertain ∧ authority = «rebbi-jehudah-b-hagra»)

def ordinary (t : Time) := t = .after

theorem exceptional (t : Time) :
    (convert «rebbi-jehudah-b-hagra» t ∧ ¬ ordinary t) ↔ t = .uncertain := by
  cases t <;> simp [convert,ordinary]

def presumption (p : Person) (initiallyBound : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ initiallyBound

theorem initialStatus (initial : Prop) :
    (presumption «rabbi-shimon-b-lakish» initial ↔
      convert «rebbi-jehudah-b-hagra» .uncertain) ↔ initial := by
  simp [presumption,convert]

theorem consistentDistinction :
    presumption «rabbi-shimon-b-lakish» True ∧
    (presumption «rabbi-shimon-b-lakish» False ↔ ordinary .uncertain) ∧
    ¬ (presumption «rabbi-shimon-b-lakish» False ↔
      convert «rebbi-jehudah-b-hagra» .uncertain) := by
  simp [presumption,ordinary,convert]

-- Joḥanan directs the question to Judah ben Hagra, Resh Lakish to
-- the Sages. An observed positive answer alone cannot choose between
-- them, even when the possible respondents differ on conversion.
inductive Target where | judah | sages deriving DecidableEq

def reconstruction (via speaker : Person) (t : Target) :=
  speaker = «rabbi-meir» ∧
    ((via = «rabbi-yochanan-b-napacha» ∧ t = .judah) ∨
     (via = «rabbi-shimon-b-lakish» ∧ t = .sages))

theorem attribution (t : Target) :
    reconstruction «rabbi-yochanan-b-napacha» «rabbi-meir» t ↔
    ¬ reconstruction «rabbi-shimon-b-lakish» «rabbi-meir» t := by
  cases t <;> simp [reconstruction,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

theorem answerAlone (agree : Target → Prop) (yes : ∀ t, agree t) :
    ¬ ∃ f : Prop → Person,
      f (agree .judah) = «rabbi-yochanan-b-napacha» ∧
      f (agree .sages) = «rabbi-shimon-b-lakish» := by
  rintro ⟨f,a,b⟩
  have eq := propext (iff_of_true (yes .judah) (yes .sages))
  rw [eq,b] at a
  simp [«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at a

end Talmud.GleaningDoubt
