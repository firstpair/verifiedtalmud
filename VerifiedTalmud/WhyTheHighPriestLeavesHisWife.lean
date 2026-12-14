import VerifiedTalmud.Catalog
/-! 6a:4–5. The first flag asks about his removal to the chamber, the second about his separation from his wife. Either source explains the removal to the chamber, but neither explains the separation from his wife, which is what the question means. The flags record that his wife may turn out to be a doubtful menstruant and that he has relations with her. Together they would make him impure. Rabbi Yehuda ben Beteira, who gives the reason, is left unnamed because the catalog has two entries of that name. -/
namespace Talmud.WhyTheHighPriestLeavesHisWife
open Catalog

def paragraph4 : List String := ["מפרישין", "כהן", "גדול", "וכו'", "למה", "מפרישין", "למה", "מפרישין", "כדקאמרי'", "אי", "לר'", "יוחנן", "כדאית", "ליה", "אי", "לריש", "לקיש", "כדאית", "ליה"]
def paragraph5 : List String := ["הכי", "קאמר", "מביתו", "למה", "פירש", "תניא", "ר'", "יהודה", "בן", "בתירה", "אומר", "שמא", "תמצא", "אשתו", "ספק", "נדה", "ויבא", "עליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev answeredBySource (toChamber fromWife : Bool) := toChamber && !fromWife
abbrev riskOfImpurity (doubtfulNidda relations : Bool) := doubtfulNidda && relations

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["לר'", "יוחנן", "כדאית", "ליה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 4 = ["לריש", "לקיש", "כדאית", "ליה"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 5 = ["אי", "לר'", "יוחנן", "כדאית", "ליה"]) ∧
    (answeredBySource c w = true ↔ c = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 5 = ["שמא", "תמצא", "אשתו", "ספק", "נדה"]) ∧
    (riskOfImpurity d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.WhyTheHighPriestLeavesHisWife
