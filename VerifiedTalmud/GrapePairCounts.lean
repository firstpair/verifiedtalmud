import VerifiedTalmud.Catalog
/-! 38b:4. Count prohibitions. The comparison with Rava is limited to a single kind. -/
namespace Talmud.GrapePairCounts
open Catalog

def words : List String := ["אמר", "אביי", "אכל", "חרצן", "לוקה", "שתים", "אכל", "זג", "לוקה", "שתים", "אכל", "חרצן", "וזג", "לוקה", "שלש", "רבא", "אמר", "אינו", "לוקה", "אלא", "אחת", "שאינו", "לוקה", "אלאו", "שבכללות"]

def counts (p : Person) (seed skin : Bool) : Nat :=
  seed.toNat + skin.toNat + (if p = «abaye» ∧ (seed || skin) then 1 else 0)
theorem shared : counts «abaye» true false + counts «abaye» false true = counts «abaye» true true + 1 ∧
    counts «abaye» true true = 3 := by decide
theorem oneKind (seed skin : Bool) (h : seed ≠ skin) :
    counts «abaye» seed skin = counts «rava» seed skin + 1 ∧ counts «rava» seed skin = 1 := by
  cases seed <;> cases skin <;> first | decide | contradiction

end Talmud.GrapePairCounts
