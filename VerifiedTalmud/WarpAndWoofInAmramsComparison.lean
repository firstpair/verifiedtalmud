import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:6. Use the two crimson strands as the common count in Rabbi Amram’s explanation. Keep thickness as a separate coordinate. Follow the aligned explanation that the woof is thicker than the warp. The thighs are compared with woof and the arms with warp. -/
namespace Talmud.WarpAndWoofInAmramsComparison
open Catalog

def words : List String := ["א\"ר", "עמרם", "תנא", "ב'", "ירכותיו", "כב'", "חוטין", "של", "זהורית", "וא\"ר", "עמרם", "עלה", "כשל", "ערב", "ושני", "זרועותיו", "כב'", "חוטין", "של", "זהורית", "וא\"ר", "עמרם", "עלה", "כשל", "שתי"]

abbrev threads1313 (woof warp : Nat) (thigh : Bool) := (2, if thigh then woof else warp)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-amram-niddah-25b» then decide ((words.drop 1).take 1 = ["עמרם"]) else
  false

theorem textualCase (w p : Nat) :
    (inPassage «rabbi-amram-niddah-25b» = true ∧
     (words.drop 2).take 7 = ["תנא", "ב'", "ירכותיו", "כב'", "חוטין", "של", "זהורית"]) ∧
    ((threads1313 w p true).1 = (threads1313 w p false).1) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (w p : Nat) :
    (inPassage «rabbi-amram-niddah-25b» = true ∧
     (words.drop 12).take 2 = ["כשל", "ערב"] ∧
     (words.drop 23).take 2 = ["כשל", "שתי"]) ∧
    (p < w → (threads1313 w p false).2 < (threads1313 w p true).2) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h

end Talmud.WarpAndWoofInAmramsComparison
