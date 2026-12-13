import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:2-3. Reports in Rabbi Yohanan’s and Bar Kappara’s names distinguish the Day of Atonement from a new moon by analogy with initiation.
MODEL: Track only two proposed filters in the surrounding explanations, personal atonement for the priests and a high-priest-only service. No universal equivalence is assumed.
-/
namespace Talmud.InitiationAtonementFilters
open Catalog

def test (v : Person) (p h : Prop) := v=«rabbi-yochanan-b-napacha» ∧ p ∨ v=«bar-kappara» ∧ h

theorem criterion (p h : Prop) (q : h → p) :
    test «bar-kappara» p h → test «rabbi-yochanan-b-napacha» p h := by
  simp [test,«rabbi-yochanan-b-napacha»,«bar-kappara»] at * <;> grind

theorem boundary (p h : Prop) (q : test «rabbi-yochanan-b-napacha» p h ∨ test «bar-kappara» p h) :
    ¬(test «rabbi-yochanan-b-napacha» p h ∧ test «bar-kappara» p h) ↔ (p ↔ ¬h) := by
  simp [test,«rabbi-yochanan-b-napacha»,«bar-kappara»] at * <;> grind

end Talmud.InitiationAtonementFilters
