import VerifiedTalmud.Catalog
/-! 5b:7–9. Read here as Babylonia and hidden as concealed affliction. These are alternative reconciliations of the reports. Rabbi Yoḥanan’s account supplies the case of bereavement. Fix no surviving children and vary the past history. -/
namespace Talmud.AlternativeDistinctionsForAfflictions
open Catalog

def paragraph7 : List String := ["ואב\"א", "הא", "לן", "והא", "להו"]
def paragraph8 : List String := ["ואי", "בעית", "אימא", "הא", "בצנעא", "הא", "בפרהסיא"]
def paragraph9 : List String := ["ובנים", "לא", "היכי", "דמי", "אילימא", "דהוו", "להו", "ומתו", "והא", "א\"ר", "יוחנן", "דין", "גרמא", "דעשיראה", "ביר", "אלא", "הא", "דלא", "הוו", "ליה", "כלל", "והא", "דהוו", "ליה", "ומתו."]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev qualifies (byPlace here hidden : Bool) := if byPlace then here else hidden
abbrev bereaved (had living : Bool) := had && !living

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (h c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 4 = ["הא", "לן", "והא", "להו"] ∧
     (words.drop 8).take 4 = ["הא", "בצנעא", "הא", "בפרהסיא"]) ∧
    (qualifies true h c = qualifies false h c ↔ h = c) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["והא", "א\"ר", "יוחנן", "דין", "גרמא", "דעשיראה", "ביר"] ∧
     (words.drop 28).take 9 = ["הא", "דלא", "הוו", "ליה", "כלל", "והא", "דהוו", "ליה", "ומתו."]) ∧
    (bereaved h false ≠ bereaved false false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AlternativeDistinctionsForAfflictions
