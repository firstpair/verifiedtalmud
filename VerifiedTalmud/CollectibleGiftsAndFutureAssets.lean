import VerifiedTalmud.Catalog
/-! 145b:1–3. Track eventual collection and current demandability separately in the loan analogy. Use ordinary share units for each asset class. Count only possessed units twice. -/
namespace Talmud.CollectibleGiftsAndFutureAssets
open Catalog

def paragraph1 : List String := ["ואין", "השביעית", "משמטתה", "ואין", "הבכור", "נוטל", "בה", "פי", "שנים:"]
def paragraph2 : List String := ["נגבית", "בב\"ד", "מאי", "טעמא", "כמלוה", "דמיא", "ואין", "בה", "משום", "רבית", "דלאו", "אדעתא", "דהכי", "יהב", "ליה", "ואין", "השביעית", "משמטתה", "דלא", "קרינא", "ביה", "לא", "יגוש"]
def paragraph3 : List String := ["ואין", "הבכור", "נוטל", "פי", "שנים", "דהוה", "ליה", "ראוי", "ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev debtTests (loanLike presentlyDemandable : Bool) := (loanLike, loanLike && presentlyDemandable)
abbrev firstbornUnits (possessed future : Nat) := 2 * possessed + future

theorem textualCase (d : Bool) :
    ((words.drop 9).take 6 = ["נגבית", "בב\"ד", "מאי", "טעמא", "כמלוה", "דמיא"] ∧
     (words.drop 24).take 8 = ["ואין", "השביעית", "משמטתה", "דלא", "קרינא", "ביה", "לא", "יגוש"]) ∧
    (debtTests true d = (true,false) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p f : Nat) :
    ((words.drop 37).take 8 = ["דהוה", "ליה", "ראוי", "ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק"]) ∧
    (firstbornUnits p f - (p+f) = p ∧ firstbornUnits 0 f = f) := by
  refine ⟨by decide, ?_⟩
  unfold firstbornUnits
  omega

end Talmud.CollectibleGiftsAndFutureAssets
