import VerifiedTalmud.Catalog
/-! 33a:9–10. The first flag marks a bite, the second sin. It is not the arvad that kills but sin, so the bite alone does not kill. The first flag marks a righteous victim, the second that the arvad attacked him. The arvad that bit Rabbi Ḥanina ben Dosa died, so woe to an arvad that attacks such a man. -/
namespace Talmud.ArvadAndRabbiHaninaBenDosa
open Catalog

def paragraph9 : List String := ["נטלו", "על", "כתפו", "והביאו", "לבית", "המדרש", "אמר", "להם", "ראו", "בני", "אין", "ערוד", "ממית", "אלא", "החטא", "ממית"]
def paragraph10 : List String := ["באותה", "שעה", "אמרו", "אוי", "לו", "לאדם", "שפגע", "בו", "ערוד", "ואוי", "לו", "לערוד", "שפגע", "בו", "ר'", "חנינא", "בן", "דוסא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev dies (bitten sinned : Bool) := bitten && sinned
abbrev attackerHarmed (victimRighteous attacked : Bool) := victimRighteous && attacked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 30).take 4 = ["ר'", "חנינא", "בן", "דוסא:"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 10).take 6 = ["אין", "ערוד", "ממית", "אלא", "החטא", "ממית"]) ∧
    (dies true false = false ∧ dies b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 25).take 5 = ["ואוי", "לו", "לערוד", "שפגע", "בו"]) ∧
    (attackerHarmed true true = true ∧ attackerHarmed false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArvadAndRabbiHaninaBenDosa
