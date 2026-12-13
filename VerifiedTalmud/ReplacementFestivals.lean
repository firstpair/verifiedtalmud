import VerifiedTalmud.Catalog
/-! 5b:11. Compare pooling the counts with restarting the count upon substitution. The only threshold under consideration is three festivals. -/
namespace Talmud.ReplacementFestivals
open Catalog

def words : List String := ["שעברו", "עליו", "שני", "רגלים", "והומם", "וחיללו", "על", "אחר", "ועבר", "עליו", "רגל", "אחד"]

def counted (p : Person) (old fresh : Nat) := if p = «rav-sheshet» then fresh else old + fresh
theorem actual : 2+1 = 3 ∧ counted «rav-sheshet» 2 1 = 1 ∧ words[2]? = some "שני" ∧
    words[11]? = some "אחד" := by decide
theorem difference (old fresh : Nat) :
    (3 ≤ old + fresh ∧ counted «rav-sheshet» old fresh < 3) ↔ fresh < 3 ∧ 3 - fresh ≤ old := by
  simp [counted]; omega
theorem more (n : Nat) : 3 ≤ counted «rav-sheshet» 2 (1+n) ↔ 2 ≤ n := by
  simp [counted]; omega

end Talmud.ReplacementFestivals
