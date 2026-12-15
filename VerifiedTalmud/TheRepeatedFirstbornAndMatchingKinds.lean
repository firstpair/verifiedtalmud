import VerifiedTalmud.Catalog
/-! 5b:26. Model only Yose the Galilean’s species test. Apply the same matching rule across the three listed kinds as in the aligned explanation. -/
namespace Talmud.TheRepeatedFirstbornAndMatchingKinds
open Catalog

def words : List String := ["ורבי", "יוסי", "הגלילי", "אם", "כן", "ליכתוב", "קרא", "אך", "בכור", "שור", "כשב", "ועז", "בכור", "בכור", "למה", "לי", "אלא", "לאו", "ש\"מ", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]

inductive Kind where | cattle | sheep | goats deriving DecidableEq
abbrev qualifies (mother child : Kind) := mother = child

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 19).take 6 = ["עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]) ∧
    (qualifies .cattle .cattle ∧ ¬ qualifies .cattle .sheep ∧ ¬ qualifies .cattle .goats) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Kind) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 5 = ["אך", "בכור", "שור", "כשב", "ועז"] ∧
     (words.drop 12).take 4 = ["בכור", "בכור", "למה", "לי"]) ∧
    (qualifies a c → qualifies b c → a = b) := by
  refine ⟨by decide, ?_⟩
  intro h k; exact h.trans k.symm

end Talmud.TheRepeatedFirstbornAndMatchingKinds
