import VerifiedTalmud.Catalog
/-! 68a:6–7. The first flag marks forbidden food that detracts from the flavor from the outset, the second that it enhanced it first. A case that detracts from the outset is disputed. The first flag marks the narrow reading of Rabbi Yoḥanan, the second food that enhanced the flavor and then detracted. On the narrow reading that case is forbidden by all; otherwise it is disputed. The dilemma stands (teiku). -/
namespace Talmud.DetractsFromTheOutset
open Catalog

def paragraph6 : List String := ["ור'", "יוחנן", "אמר", "בפוגם", "מעיקרא", "מחלוקת"]
def paragraph7 : List String := ["איבעיא", "להו", "בפוגם", "מעיקרא", "מחלוקת", "אבל", "השביח", "ולבסוף", "פגם", "דברי", "הכל", "אסור", "או", "דלמא", "בין", "בזו", "ובין", "בזו", "מחלוקת", "תיקו"]

def words : List String := paragraph6 ++ paragraph7
abbrev disputed (detractsFromStart enhancedFirst : Bool) : Bool := detractsFromStart || enhancedFirst
abbrev disputedNarrow (narrowReading enhancedThenDetracted : Bool) : Bool := enhancedThenDetracted && !narrowReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["בפוגם", "מעיקרא", "מחלוקת"]) ∧
    (disputed true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["אבל", "השביח", "ולבסוף", "פגם", "דברי", "הכל", "אסור"]) ∧
    (disputedNarrow n true = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DetractsFromTheOutset
