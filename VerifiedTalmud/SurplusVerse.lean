import VerifiedTalmud.Catalog
/-! 4a:18. Pinhas applies the if-unneeded principle. The two candidate uses are restricted to the two changes considered here. -/
namespace Talmud.SurplusVerse
open Catalog

def useFor (teacher : Person) (already changeOwner : Prop) :=
  teacher = «rav-pinehas-b-rav-ami» ∧ (changeOwner ↔ already)

theorem unique (x a b : Prop) (ha : useFor «rav-pinehas-b-rav-ami» x a) (hb : useFor «rav-pinehas-b-rav-ami» x b) :
    a ↔ b := ha.2.trans hb.2.symm

theorem reassign (owner : Prop) (h : useFor «rav-pinehas-b-rav-ami» True owner) : owner := h.2.mpr trivial

end Talmud.SurplusVerse
