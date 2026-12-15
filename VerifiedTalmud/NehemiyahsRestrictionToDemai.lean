import VerifiedTalmud.Catalog
/-! 115b:13–14. The first flag describes the produce set aside, the second the produce for which it is set aside. Keep the other cases fixed. For two impure lots the reply invokes uncertainty about tithing. -/
namespace Talmud.NehemiyahsRestrictionToDemai
open Catalog

def paragraph13 : List String := ["ורבי", "נחמיה", "(מטמא", "אטמא)", "מי", "תרמינן"]
def paragraph14 : List String := ["והתניא", "תורמין", "מן", "הטמא", "על", "הטמא", "ומן", "הטהור", "על", "הטהור", "ומן", "הטהור", "על", "הטמא", "אבל", "לא", "מן", "הטמא", "על", "הטהור", "ר'", "נחמיה", "אומר", "אף", "מן", "הטמא", "על", "הטמא", "לא", "התירו", "לתרום", "אלא", "בשל", "דמאי", "הכא", "נמי", "בשל", "דמאי"]

def words : List String := paragraph13 ++ paragraph14
abbrev teacher := «rabbi-nehemiyah»
abbrev general (sourcePure targetPure : Bool) := sourcePure || !targetPure
abbrev limited (s t doubtful : Bool) := general s t && (s || t || doubtful)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 0).take 2 = ["ורבי", "נחמיה"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 7).take 5 = ["תורמין", "מן", "הטמא", "על", "הטמא"] ∧
     (words.drop 20).take 6 = ["אבל", "לא", "מן", "הטמא", "על", "הטהור"]) ∧
    (general s t = false ↔ s = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s t d : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 29).take 11 = ["אף", "מן", "הטמא", "על", "הטמא", "לא", "התירו", "לתרום", "אלא", "בשל", "דמאי"] ∧
     (words.drop 40).take 4 = ["הכא", "נמי", "בשל", "דמאי"]) ∧
    (teacher = «rabbi-nehemiyah» ∧ (limited s t d ≠ general s t ↔ s = false ∧ t = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases d <;> decide

end Talmud.NehemiyahsRestrictionToDemai
