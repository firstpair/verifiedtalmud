import VerifiedTalmud.Catalog
/-! 57a:11. Express support as pairs of equal units. Compare Tarfon’s all-teruma option to Akiva’s fixed division. -/
namespace Talmud.BetrothedSupport
open Catalog

def words : List String := ["רבי", "טרפון", "אומר", "נותנין", "לה", "הכל", "תרומה", "רבי", "עקיבא", "אומר", "מחצה", "חולין", "ומחצה", "תרומה"]

def allocation (p : Person) (half : Nat) :=
  if p = «rabbi-tarfon» then (2*half,0) else (half,half)
theorem conservation (n : Nat) :
    (allocation «rabbi-tarfon» n).1 + (allocation «rabbi-tarfon» n).2 =
    (allocation «rabbi-akiva» n).1 + (allocation «rabbi-akiva» n).2 := by
  have h : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  simp [allocation,h]; omega
theorem exchanged (n : Nat) : (allocation «rabbi-tarfon» n).1 - (allocation «rabbi-akiva» n).1 =
    (allocation «rabbi-akiva» n).2 ∧ (allocation «rabbi-akiva» n).2 = n := by
  have h : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  simp [allocation,h]; omega
theorem coincide (n : Nat) : allocation «rabbi-tarfon» n = allocation «rabbi-akiva» n ↔ n = 0 := by
  have h : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  simp [allocation,h]; omega

end Talmud.BetrothedSupport
