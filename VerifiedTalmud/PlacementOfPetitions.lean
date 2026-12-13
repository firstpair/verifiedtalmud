import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:3:13. Eudaimon asks where to insert a prayer. Mana assigns future petitions to Service and past matters to Thanksgiving.
MODEL: Classify clauses by date relative to prayer. Leave present and undated clauses unassigned.
-/
namespace Talmud.PlacementOfPetitions
open Catalog

def test (v : Person) (date prayer : Nat) (service thanks : Prop) := v=«rebbi-eudaimon-of-sepphoris» ∧ (service ↔ prayer<date) ∧ (thanks ↔ date<prayer)

theorem criterion (d p : Nat) (s t : Prop) (h : test «rebbi-eudaimon-of-sepphoris» d p s t) :
    ¬(s ∧ t) ∧ (¬s ∧ ¬t ↔ d=p) := by
  simp [test] at * <;> grind

theorem boundary (d p q : Nat) (s t u v : Prop) (h : test «rebbi-eudaimon-of-sepphoris» d p s t) (k : test «rebbi-eudaimon-of-sepphoris» d q u v) :
    s ∧ v ↔ p<d ∧ d<q := by
  simp [test] at * <;> grind

end Talmud.PlacementOfPetitions
