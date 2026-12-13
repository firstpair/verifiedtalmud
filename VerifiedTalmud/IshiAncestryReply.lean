import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 123b:4. Rabba bar Sheila traces Ishi to Manasseh in answer to the Simeonite example.
MODEL: Count leaders separately from the 500 men for genealogical inference only. Assume all sons of that Ishi inherit Joseph ancestry through Manasseh. No claim about each Simeonite.
-/
namespace Talmud.IshiAncestryReply
open Catalog

def test (v : Person) (s j n : Nat) := v=«rabba-bar-sheila» ∧ (s≤j ∧ j≤n)

theorem criterion (j n : Nat) (h : test «rabba-bar-sheila» 4 j n) :
    4≤n ∧ n-j≤n-4 := by
  simp [test] at * <;> grind

theorem boundary (j n : Nat) (h : test «rabba-bar-sheila» 4 j n) (q : n≤4) :
    j=n ∧ j=4 := by
  simp [test] at * <;> grind

end Talmud.IshiAncestryReply
