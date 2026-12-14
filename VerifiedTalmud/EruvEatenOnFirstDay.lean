import VerifiedTalmud.Catalog
/-! 38a:5–6. A true flag means it was eaten on the first day. Count each day as its own sanctity. -/
namespace Talmud.EruvEatenOnFirstDay
open Catalog

def paragraph5 : List String := ["נאכל", "בראשון", "עירובו", "לראשון", "ואין", "עירובו", "לשני"]
def paragraph6 : List String := ["אמר", "(להן)", "ר'", "אליעזר", "מודים", "אתם", "לי", "שהן", "שתי", "קדושות:"]

def words : List String := paragraph5 ++ paragraph6
abbrev validSecondDay (eatenOnFirst : Bool) := !eatenOnFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["נאכל", "בראשון", "עירובו", "לראשון", "ואין", "עירובו", "לשני"]) ∧
    (validSecondDay e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 5 = ["מודים", "אתם", "לי", "שהן", "שתי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EruvEatenOnFirstDay
