import VerifiedTalmud.Catalog
/-! 6b:21–23. Rank quality numerically. The injured party’s best field supplies the benchmark in Rabbi Yishmael’s explanation. Model the choice between the debtor’s two fields. Assume the higher grade suffices. -/
namespace Talmud.TwoStandardsForChoosingThePayingField
open Catalog

def paragraph21 : List String := ["ורבי", "ישמעאל", "אהני", "גזרה", "שוה", "ואהני", "קרא", "אהני", "גזרה", "שוה", "כדקאמינא"]
def paragraph22 : List String := ["אהני", "קרא", "כגון", "דאית", "ליה", "למזיק", "עידית", "וזיבורית", "ועידית", "לניזק", "וזיבורית", "דמזיק", "לא", "שויא", "כעידית", "דניזק", "דמשלם", "ליה", "ממיטב", "דידיה"]
def paragraph23 : List String := ["דלא", "מצי", "אמר", "ליה", "תא", "את", "גבי", "מזיבורית", "אלא", "גבי", "ממיטב"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev adequate (quality benchmark : Nat) := benchmark ≤ quality
abbrev selectLand (low high benchmark : Nat) := if adequate low benchmark then low else high

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (low benchmark : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 4 = ["אהני", "גזרה", "שוה", "כדקאמינא"] ∧
     (words.drop 21).take 6 = ["וזיבורית", "דמזיק", "לא", "שויא", "כעידית", "דניזק"]) ∧
    (low < benchmark → ¬ adequate low benchmark) := by
  refine ⟨by decide, ?_⟩
  unfold adequate; omega

theorem consequence (low high b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 11 = ["דלא", "מצי", "אמר", "ליה", "תא", "את", "גבי", "מזיבורית", "אלא", "גבי", "ממיטב"]) ∧
    (low < b → b ≤ high → selectLand low high b = high ∧ adequate high b) := by
  refine ⟨by decide, ?_⟩
  unfold selectLand adequate; split <;> omega

end Talmud.TwoStandardsForChoosingThePayingField
