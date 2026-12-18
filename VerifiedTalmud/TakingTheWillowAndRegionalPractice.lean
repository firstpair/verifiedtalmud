import VerifiedTalmud.Catalog
/-! 43b:14–15. Rav Yosef at 43b:8 suggests that setting them upright suffices. Evidence that taking is required defeats that proposal even if they were also set upright. The proposed implication runs from no override in the Diaspora to no override in the Land of Israel. The objection concerns lulav and is tested as a proposed counterexample. -/
namespace Talmud.TakingTheWillowAndRegionalPractice
open Catalog

def paragraph14 : List String := ["אלמא", "בנטילה", "היא", "תיובתא"]
def paragraph15 : List String := ["ואלא", "נדחו", "כיון", "דאנן", "לא", "דחינן", "אינהו", "נמי", "לא", "דחו", "והא", "יום", "טוב", "הראשון", "דלדידן", "לא", "דחי", "ולדידהו", "דחי"]

def words : List String := paragraph14 ++ paragraph15
def context43bp8 : List String := ["ואלא", "קשיא", "אמר", "רב", "יוסף", "מאן", "לימא", "לן", "דערבה", "בנטילה", "דלמא", "בזקיפה"]
abbrev compatible2024 (onlyStanding taking : Bool) := !(onlyStanding && taking)
abbrev parity2024 (here there : Bool) := here || !there
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context43bp8.drop 3).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["אלמא", "בנטילה", "היא", "תיובתא"]) ∧
    (compatible2024 true t ≠ compatible2024 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 8 = ["כיון", "דאנן", "לא", "דחינן", "אינהו", "נמי", "לא", "דחו"] ∧
     (words.drop 14).take 9 = ["והא", "יום", "טוב", "הראשון", "דלדידן", "לא", "דחי", "ולדידהו", "דחי"]) ∧
    (parity2024 d i = false ↔ d = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.TakingTheWillowAndRegionalPractice
