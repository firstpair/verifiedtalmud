import VerifiedTalmud.Catalog
/-! 28a:1–2. Asked. No concern for death. -/
namespace Talmud.NoConcernForDeath
open Catalog

def paragraph1 : List String := ["לכתחלה", "קתני", "ולימא", "ליה", "גזירה", "דלמא", "קדים", "וחליץ", "לראשונה", "ברישא", "ולא", "מתייבמות", "קתני", "דליכא", "דין", "יבום", "הכא", "כלל"]
def paragraph2 : List String := ["ולימא", "ליה", "גזירה", "שמא", "ימות", "ואסור", "לבטל", "מצות", "יבמין", "ר'", "יוחנן", "למיתה", "לא", "חייש"]

def words : List String := paragraph1 ++ paragraph2
abbrev concern3952 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["ולימא", "ליה", "גזירה", "שמא", "ימות"]) ∧
    (concern3952 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 5 = ["ר'", "יוחנן", "למיתה", "לא", "חייש"]) ∧
    (concern3952 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoConcernForDeath
