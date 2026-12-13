import VerifiedTalmud.Catalog
/-! 39a:8. Parse the change of perspective in the oath. The text specifies who determines its meaning. -/
namespace Talmud.OathAuthority
open Catalog

def words : List String := ["שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעת", "המקום", "ועל", "דעתי"]

inductive Voice where | hearers | divine | speaker (p : Person) deriving DecidableEq
def authorities (p : Person) : List String → List Voice
  | "שלא" :: "על" :: "דעתכם" :: "אני" :: "משביע" :: "אתכם" ::
    "אלא" :: "על" :: "דעת" :: "המקום" :: "ועל" :: "דעתי" :: [] => [.divine,.speaker p]
  | _ => []
theorem reading (v : Voice) : v ∈ authorities «moses» words ↔ v = .divine ∨ v = .speaker «moses» := by
  simp [words, authorities]
theorem invariant (f g : Voice → Nat) (d : f .divine = g .divine)
    (s : f (.speaker «moses») = g (.speaker «moses»)) :
    (authorities «moses» words).map f = (authorities «moses» words).map g := by
  simp [words,authorities,d,s]
theorem excluded : .hearers ∉ authorities «moses» words := by decide

end Talmud.OathAuthority
