import VerifiedTalmud.Catalog
/-! 116a:11. The flags mark that she is the wife of the one and the sister of the other. She was Rabbi Eliezer’s wife. She was Rabban Gamliel’s sister, which makes Rabbi Eliezer and Rabban Gamliel brothers-in-law; marriage alone would not. -/
namespace Talmud.ImmaShalomAndThePhilosopher
open Catalog

def words : List String := ["אימא", "שלום", "דביתהו", "דרבי", "אליעזר", "אחתיה", "דרבן", "גמליאל", "הואי", "הוה", "ההוא", "פילוסופא", "בשבבותיה"]

abbrev inLaws (wifeOfOne sisterOfOther : Bool) : Bool := wifeOfOne && sisterOfOther

def inPassage (p : Person) : Bool :=
  if p = «ema-shalom» then decide ((words.drop 0).take 2 = ["אימא", "שלום"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["דרבי", "אליעזר"]) else
  if p = «rabban-gamliel» then decide ((words.drop 6).take 2 = ["דרבן", "גמליאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ema-shalom» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 5 = ["אימא", "שלום", "דביתהו", "דרבי", "אליעזר"]) ∧
    (inLaws true true = true ∧ inLaws false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «ema-shalom» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 4 = ["אחתיה", "דרבן", "גמליאל", "הואי"]) ∧
    (inLaws w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ImmaShalomAndThePhilosopher
