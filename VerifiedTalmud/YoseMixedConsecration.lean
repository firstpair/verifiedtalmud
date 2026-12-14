import VerifiedTalmud.Catalog
/-! 26a:12–14. In the explanation of Rabbi Yose’s case, contrast preserving the original disqualification with clearing it on substitution. Ignore other grounds of ineligibility. Hold sanctity fixed. Compare an ineligible original and a hypothetically eligible replacement to identify the change rejected in the passage. -/
namespace Talmud.YoseMixedConsecration
open Catalog

def paragraph12 : List String := ["תניא", "אידך", "אמר", "בהמה", "זו", "חציה", "עולה", "וחציה", "שלמים", "קדושה", "ואינה", "קריבה", "עושה", "תמורה", "ותמורתו", "כיוצא", "בו"]
def paragraph13 : List String := ["מני", "רבי", "יוסי", "היא", "פשיטא", "דקדושה", "ואינה", "קריבה"]
def paragraph14 : List String := ["תמורתה", "איצטריך", "ליה", "דמהו", "דתימא", "נהי", "דהיא", "לא", "קרבה", "תמורתה", "תקרב", "קא", "משמע", "לן", "מאי", "שנא", "היא", "דלא", "קרבה", "דהויא", "לה", "קדושה", "דחויה", "תמורתה", "נמי", "מכח", "קדושה", "דחויה", "קאתיא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev fit (sacred deferred : Bool) := sacred && !deferred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 1 = ["יוסי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 5 = ["קדושה", "ואינה", "קריבה", "עושה", "תמורה"] ∧
     (words.drop 48).take 6 = ["תמורתה", "נמי", "מכח", "קדושה", "דחויה", "קאתיא"]) ∧
    (fit s d ≠ fit s false ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 9 = ["נהי", "דהיא", "לא", "קרבה", "תמורתה", "תקרב", "קא", "משמע", "לן"]) ∧
    ((fit true a = false ∧ fit true b = true) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YoseMixedConsecration
