import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:16. Yose ben Abun conditions the brothers’ selling arrangement on avoiding shopkeeping. There are competing explanations.
MODEL: Contrast regular use of one site with constant selling, holding the family exception fixed.
-/
namespace Talmud.BrothersMarketRestriction
open Catalog

def test (v : Person) (siteReading fixed constant : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (siteReading → ¬fixed) ∧ (¬siteReading → ¬constant)

theorem criterion (f c : Prop) :
    test «rebbi-yose-b-rebbu-abun» True f c ∧ ¬test «rebbi-yose-b-rebbu-abun» False f c ↔ ¬f ∧ c := by
  simp [test] at * <;> grind

theorem boundary (f c : Prop) :
    (test «rebbi-yose-b-rebbu-abun» True f c ↔ test «rebbi-yose-b-rebbu-abun» False f c) ↔ (f ↔ c) := by
  simp [test] at * <;> grind

end Talmud.BrothersMarketRestriction
