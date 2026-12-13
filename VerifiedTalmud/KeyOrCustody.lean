import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:4:6.
MODEL: Fix a sale, with delivery of the pail or storage inside as
reported sufficient acts. In two restricted models the key transfers
custody only or control of the house. Exclude all other acts.
-/

namespace Talmud.KeyOrCustody
open Catalog

def cistern (authority : Person) (handover now : Nat) : Prop :=
  authority = «rabbi-yehoshua-b-levi» ∧ handover ≤ now

def occupied (authority : Person) (storage now : Nat) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧ storage ≤ now

def home (questioner reader : Person) (control : Bool) (key storage now : Nat) : Prop :=
  questioner = «rabbi-yehudah-b-pazi» ∧ reader = «rebbi-zachariah-the-son-in-law-of-rebbi-levi» ∧
  (occupied «rabbi-yochanan-b-napacha» storage now ∨ (control = true ∧ key ≤ now))

theorem interval (k s n : Nat) :
    (home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» true k s n ∧
      ¬ home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» false k s n) ↔
    k ≤ n ∧ n < s := by
  simp [home,occupied]
  omega

theorem decidingCase (k s : Nat) :
    (∃ n, home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» true k s n ∧
      ¬ home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» false k s n) ↔
    k < s := by
  simp only [interval]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨k,Nat.le_refl _,h⟩

theorem robustAcquisition (k s n : Nat) :
    (∀ c, home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» c k s n) ↔
    occupied «rabbi-yochanan-b-napacha» s n := by
  simp [home]
  exact Or.inl

theorem pailAnalogy (k s : Nat) (h : k < s) (c : Bool) :
    (∀ n, cistern «rabbi-yehoshua-b-levi» k n ↔
      home «rabbi-yehudah-b-pazi» «rebbi-zachariah-the-son-in-law-of-rebbi-levi» c k s n) ↔
    c = true := by
  constructor
  · intro e
    have f := (e k).mp ⟨rfl,Nat.le_refl _⟩
    simp [home,occupied,Nat.not_le.mpr h] at f
    exact f
  · rintro rfl n
    simp [cistern,home,occupied]
    omega

end Talmud.KeyOrCustody
