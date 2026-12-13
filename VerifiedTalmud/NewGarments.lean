import VerifiedTalmud.Catalog

namespace Talmud.NewGarments
open Catalog

/- SOURCE: Jerusalem Berakhot 9:3:1–2. A used garment may be
new to its recipient. Two transmitters give different purchase
formulas and the same gift formula. Wearing has its own formula.

MODELING: among acquisitions new to the wearer, record only
the blessing attributed to acquisition, then the separate
blessing on wearing if applicable. No negative ruling about
an acquisition that is not new to the wearer is supplied. -/
inductive Mode where | purchase | gift
  deriving DecidableEq
open Mode

inductive Formula where | lifeAndTime | time | good | clothes
  deriving DecidableEq
open Formula

def formula (via : Person) (m : Mode) (f : Formula) :=
  (via = «rabbi-yaakov-b-zavdi» ∧ f = if m = purchase then lifeAndTime else good) ∨
  (via = «rebbi-abba-father-of-rebbi-abba-mari» ∧ f = if m = purchase then time else good)

theorem verbatim (m : Mode) (a b : Formula)
    (x : formula «rabbi-yaakov-b-zavdi» m a)
    (y : formula «rebbi-abba-father-of-rebbi-abba-mari» m b) :
    a = b ↔ m = gift := by
  have ne : «rabbi-yaakov-b-zavdi» ≠ «rebbi-abba-father-of-rebbi-abba-mari» := by decide
  cases m <;> simp [formula,ne,Ne.symm ne] at x y <;> simp [x,y]

theorem common_decoding (p : Person) (m : Mode) (f : Formula) (h : formula p m f) :
    (m = gift ↔ f = good) ∧ (m = purchase ↔ f = time ∨ f = lifeAndTime) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases m <;> decide

theorem source_recovery (p q : Person) (m : Mode) (f : Formula)
    (x : formula p m f) (y : formula q m f) (ne : p ≠ q) :
    m = gift ∧ f = good := by
  rcases x with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases y with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> cases m <;> simp_all

def words (f : Formula) (wear : Bool) := f :: if wear then [clothes] else []

theorem record_recovers_event (p q : Person) (x y : Mode) (a b : Formula) (u v : Bool)
    (ha : formula p x a) (hb : formula q y b) (eq : words a u = words b v) :
    x = y ∧ u = v := by
  have hu : u = v := by cases u <;> cases v <;> simp [words] at eq ⊢
  have hab : a = b := (List.cons.inj eq).1
  have hx := (common_decoding _ _ _ ha).1
  have hy := (common_decoding _ _ _ hb).1
  cases x <;> cases y <;> grind

/- Old stock is included when personally new. A model requiring
factory-new goods would lose the explicitly included cases. -/
def included (authority : Person) (unused newToOwner : Prop) :=
  authority = «rabbi-chiyya-b-abba» ∧ (unused ∨ newToOwner)

theorem additional_cases (unused newToOwner : Prop) :
    (included «rabbi-chiyya-b-abba» unused newToOwner ∧ ¬ unused) ↔
      newToOwner ∧ ¬ unused := by
  simp [included]
  grind

theorem same_record :
    ¬ ∃ identify : List Formula → Prop, ∀ unused p m f wear,
      included «rabbi-chiyya-b-abba» unused True → formula p m f →
      (identify (words f wear) ↔ unused) := by
  rintro ⟨identify,works⟩
  have a : formula «rabbi-yaakov-b-zavdi» purchase lifeAndTime := Or.inl ⟨rfl,rfl⟩
  have ambiguous (p : Person) (f : Formula) (h : formula p purchase f) : False := by
    have yes := works True _ _ _ true ⟨rfl,Or.inr trivial⟩ h
    have no := works False _ _ _ true ⟨rfl,Or.inr trivial⟩ h
    exact no.mp (yes.mpr trivial)
  exact ambiguous _ _ a

end Talmud.NewGarments
