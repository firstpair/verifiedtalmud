import VerifiedTalmud.Catalog
/-! 79b:12–13. When they cling to her. With children who cling to the woman, proof about them is needed only when there are two wives. -/
namespace Talmud.ProofForChildrenFromOverseas
open Catalog

def paragraph12 : List String := ["גמ׳", "אמר", "רבה", "בר", "רב", "הונא", "וכולן", "בכרוכים", "אחריה"]
def paragraph13 : List String := ["תנו", "רבנן", "אשה", "נשאתי", "במדינת", "הים", "מביא", "ראיה", "על", "האשה", "וא\"צ", "להביא", "ראיה", "על", "הבנים", "ומביא", "ראיה", "על", "הגדולים", "ואין", "צריך", "להביא", "ראיה", "על", "הקטנים", "במה", "דברים", "אמורים", "באשה", "אחת", "אבל", "בשתי", "נשים", "מביא", "ראיה", "על", "האשה", "ועל", "הבנים", "על", "הגדולים", "ועל", "הקטנים"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsProof (twoWives clingToHer : Bool) := twoWives || !clingToHer

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 3 = ["וכולן", "בכרוכים", "אחריה"]) ∧
    (needsProof false c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 37).take 11 = ["באשה", "אחת", "אבל", "בשתי", "נשים", "מביא", "ראיה", "על", "האשה", "ועל", "הבנים"]) ∧
    (needsProof t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ProofForChildrenFromOverseas
