import VerifiedTalmud.Catalog
/-! 7a:22–24. Model the contrast as described by the speakers in this passage. Turbidity prompts the question without answering it. Compare the two hypotheses before the unfinished grammatical distinction. Count only the prohibition from bodily origin, leaving the final reading open. -/
namespace Talmud.TheTurbidCaseBeforeRavSheshet
open Catalog

def paragraph22 : List String := ["שהיוצא", "מן", "הטמא", "וכו':", "בעו", "מינה", "מרב", "ששת", "מי", "רגלים", "של", "חמור", "מהו"]
def paragraph23 : List String := ["ותיבעי", "(ליה)", "דסוסים", "וגמלים", "דסוסים", "וגמלים", "לא", "מיבעיא", "להו", "דלא", "עכירי", "ולא", "דמו", "לחלב", "מיא", "עול", "מיא", "נפוק", "כי", "קמיבעיא", "להו", "דחמור", "דעכירי", "ודמו", "לחלב", "מאי", "מגופיה", "קא", "מימצצי", "ואסירי", "או", "דלמא", "מיא", "עול", "מיא", "נפוק", "והאי", "דעכירי", "הבלא", "דבישרא", "הוא"]
def paragraph24 : List String := ["אמר", "להו", "רב", "ששת", "תניתוה", "שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור", "מטמא", "לא", "קאמר", "אלא", "מן"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
inductive Source where | horse | camel | donkey deriving DecidableEq
abbrev turbid (s : Source) := s = .donkey
abbrev forbidden (fromBody kosher : Bool) := fromBody && !kosher

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 54).take 4 = ["אמר", "להו", "רב", "ששת"]) else
  false

theorem textualCase (s : Source) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 4 = ["בעו", "מינה", "מרב", "ששת"] ∧
     (words.drop 17).take 5 = ["דסוסים", "וגמלים", "לא", "מיבעיא", "להו"] ∧
     (words.drop 31).take 4 = ["כי", "קמיבעיא", "להו", "דחמור"]) ∧
    (turbid s ↔ s ≠ .horse ∧ s ≠ .camel) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 4 = ["מגופיה", "קא", "מימצצי", "ואסירי"] ∧
     (words.drop 59).take 8 = ["שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור"]) ∧
    (forbidden true k ≠ forbidden false k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheTurbidCaseBeforeRavSheshet
