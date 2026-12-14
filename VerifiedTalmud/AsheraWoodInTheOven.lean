import VerifiedTalmud.Catalog
/-! 49a:10–11. The first flag marks a new oven, the second that it was fired with the ashera wood. A new oven, hardened by the fire, is demolished; an old one is only cooled. The first flag marks the dissenting Tanna, written ר"א (Rabbi Eliezer in the mishna on 49b and the English; the abbreviation is not resolved here), the second that the forbidden bread was mixed with other bread. He lets the mixture be used once the benefit is cast away; the Rabbis answer that idol worship has no redemption. -/
namespace Talmud.AsheraWoodInTheOven
open Catalog

def paragraph10 : List String := ["דתנן", "נטל", "הימנה", "עצים", "אסורה", "בהנאה", "הסיק", "בה", "את", "התנור", "חדש", "יותץ", "ישן", "יוצן", "אפה", "בו", "את", "הפת", "אסורה", "בהנאה"]
def paragraph11 : List String := ["נתערבה", "באחרים", "כולן", "אסורות", "בהנאה", "ר\"א", "אומר", "יוליך", "הנאה", "לים", "המלח", "אמרו", "לו", "אין", "פדיון", "לעבודת", "כוכבים"]

def words : List String := paragraph10 ++ paragraph11
abbrev destroyOven (isNew fired : Bool) := isNew && fired
abbrev usable (byEliezer mixed : Bool) := mixed && byEliezer

theorem textualCase (n : Bool) :
    ((words.drop 10).take 4 = ["חדש", "יותץ", "ישן", "יוצן"]) ∧
    (destroyOven n true = n ∧ destroyOven n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    ((words.drop 27).take 4 = ["יוליך", "הנאה", "לים", "המלח"] ∧
     (words.drop 33).take 4 = ["אין", "פדיון", "לעבודת", "כוכבים"]) ∧
    (usable false m = false ∧ usable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AsheraWoodInTheOven
