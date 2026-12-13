import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 14b:1-2. Rav Aḥa proposes one roll. Rav Ashi moves a small portion above to answer the remaining two-in-two objection.
MODEL: Use the text’s three-to-one approximation with six as circumference and two as diameter despite the English gloss. Count width savings in subdivisions of one handbreadth. Require a positive core and positive side clearance, assuming headroom.
-/
namespace Talmud.ArkScrollClearance
open Catalog

def test (v : Person) (unit saved gap : Nat) := v=«rav-aha-b-yaakov» ∧ saved=0 ∧ gap>0 ∧ 2*unit+gap≤2*unit ∨ v=«rav-ashi» ∧ saved<2*unit ∧ gap>0 ∧ 2*unit-saved+gap≤2*unit

theorem criterion (u s g : Nat) (h : test «rav-ashi» u s g) :
    ¬test «rav-aha-b-yaakov» u s g ∧ g≤s ∧ g<2*u := by
  simp [test,«rav-aha-b-yaakov»,«rav-ashi»] at * <;> grind

theorem boundary (u g : Nat) :
    (∃ s, test «rav-ashi» u s g) ↔ 0<g ∧ g<2*u := by
  constructor
  · rintro ⟨s,h⟩
    simp [test,«rav-aha-b-yaakov»,«rav-ashi»] at h <;> omega
  · intro h
    exact ⟨g,by simp [test,«rav-aha-b-yaakov»,«rav-ashi»] <;> omega⟩

end Talmud.ArkScrollClearance
