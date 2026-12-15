import VerifiedTalmud.Catalog
/-! 41a:12. Assume an admissible amount specified by the owner, expressed in the same units as the crop. Take a crop consisting of fifty equal lots to avoid any rounding assumption. -/
namespace Talmud.AnAgentsDefaultFiftieth
open Catalog

def words : List String := ["ואלא", "הא", "דתנן", "האומר", "לשלוחו", "צא", "תרום", "תורם", "כדעת", "בעל", "הבית", "ואם", "אינו", "יודע", "דעת", "בעל", "הבית", "תורם", "בבינונית", "אחד", "מחמשים"]

abbrev portion (known : Option Nat) (crop : Nat) := known.getD (crop / 50)

theorem textualCase (k n : Nat) :
    ((words.drop 5).take 6 = ["צא", "תרום", "תורם", "כדעת", "בעל", "הבית"]) ∧
    (portion (some k) n = k) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 11).take 10 = ["ואם", "אינו", "יודע", "דעת", "בעל", "הבית", "תורם", "בבינונית", "אחד", "מחמשים"]) ∧
    (portion none (50*n) = n) := by
  refine ⟨by decide, ?_⟩
  simp [portion]

end Talmud.AnAgentsDefaultFiftieth
