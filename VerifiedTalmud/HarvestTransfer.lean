import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:4:3. Yoḥanan and Yehoshua ben Levi allow transfers both ways between first and intermediate portions but exclude first to first.
MODEL: Test relation properties using only the three reported cells. True denotes first.
-/
namespace Talmud.HarvestTransfer
open Catalog

def report (v : Person) (r : Bool → Bool → Prop) :=
  (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-yehoshua-b-levi») ∧ r true false ∧ r false true ∧ ¬r true true

theorem nontransitive (r : Bool → Bool → Prop) (h : report «rabbi-yochanan-b-napacha» r) :
    ¬ (∀ a b c, r a b → r b c → r a c) := by
  intro t; exact h.2.2.2 (t _ _ _ h.2.1 h.2.2.1)

theorem notEquivalence (r : Bool → Bool → Prop) (h : report «rabbi-yehoshua-b-levi» r) :
    ¬∃ key : Bool → Nat, ∀ a b, r a b ↔ key a=key b := by
  rintro ⟨k,e⟩; exact h.2.2.2 ((e true true).mpr rfl)

end Talmud.HarvestTransfer
