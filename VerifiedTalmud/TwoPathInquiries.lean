import VerifiedTalmud.Catalog
/-! 10a:2–4. RECONCILIATION The final explanation distinguishes two separate inquiries from one person asking about both. -/
namespace Talmud.TwoPathInquiries
open Catalog

inductive Request where | separate | joint | delegate deriving DecidableEq
def impure (p : Person) (r : Request) :=
  r = .joint ∨ (r = .delegate ∧ p = «rabbi-yose-b-chalafta»)

theorem split (r : Request) : (impure «rabbi-yose-b-chalafta» r ∧ ¬impure «rabbi-yehudah-b-ilai» r) ↔ r = .delegate := by
  cases r <;> simp [impure,show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide]

theorem classification :
    (impure «rabbi-yose-b-chalafta» .delegate ↔ impure «rabbi-yose-b-chalafta» .joint) ∧
    (impure «rabbi-yehudah-b-ilai» .delegate ↔ impure «rabbi-yehudah-b-ilai» .separate) := by
  simp [impure,show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide]

end Talmud.TwoPathInquiries
