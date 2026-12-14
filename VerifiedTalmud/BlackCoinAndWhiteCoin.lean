import VerifiedTalmud.Catalog
/-! 31a:2–3. The first flag says both witnesses testify to the same sum, the second that they contradict each other on a detail. The Sages of Neharde’a combine them even then. He was heard to combine testimonies only where they do not contradict each other. -/
namespace Talmud.BlackCoinAndWhiteCoin
open Catalog

def paragraph2 : List String := ["נהרדעי", "אמרי", "אפילו", "אחד", "אומר", "מנה", "שחור", "ואחד", "אומר", "מנה", "לבן", "מצטרפים"]
def paragraph3 : List String := ["כמאן", "כרבי", "יהושע", "בן", "קרחה", "אימר", "דשמעת", "ליה", "לרבי", "יהושע", "בן", "קרחה", "היכא", "דלא", "מכחשו", "אהדדי", "היכא", "דמכחשי", "אהדדי", "מי", "אמר"]

def words : List String := paragraph2 ++ paragraph3
abbrev nehardeaCombine (sameSum contradict : Bool) : Bool := sameSum
abbrev korhaCombine (sameSum contradict : Bool) : Bool := sameSum && !contradict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 13).take 4 = ["כרבי", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 5).take 7 = ["מנה", "שחור", "ואחד", "אומר", "מנה", "לבן", "מצטרפים"]) ∧
    (nehardeaCombine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 24).take 4 = ["היכא", "דלא", "מכחשו", "אהדדי"]) ∧
    (korhaCombine a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlackCoinAndWhiteCoin
