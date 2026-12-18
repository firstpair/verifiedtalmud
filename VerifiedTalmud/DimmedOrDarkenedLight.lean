import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53b:7–8. The flags mark that a proof was found and that only the alef reading is admitted. The question: is the word spelled with alef or ayin? The quotation about cedars uses ayin, ruling out the alef-only reading. -/
namespace Talmud.DimmedOrDarkenedLight
open Catalog

def paragraph7 : List String := ["איבעיא", "להו", "אוממות", "או", "עוממות"]
def paragraph8 : List String := ["ת\"ש", "דאמר", "רב", "חסדא", "בר", "אבדימי", "(יחזקאל", "לא,", "ח)", "ארזים", "לא", "עממוהו", "בגן", "אלהים"]

def words : List String := paragraph7 ++ paragraph8
abbrev ayinReading (proofFound alefOnly : Bool) : Bool := proofFound || !alefOnly


def participant (p : Person) : Bool :=
  if p = «rav-hisda-b-avdimi» then decide ((paragraph8.drop 2).take 4 = ["רב", "חסדא", "בר", "אבדימי"]) else
  if p = «ezekiel» then decide ((paragraph8.drop 6).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rav-hisda-b-avdimi» = true ∧
     participant «ezekiel» = true) ∧
    (((words.drop 0).take 5 = ["איבעיא", "להו", "אוממות", "או", "עוממות"]) ∧
    (ayinReading false a = !a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (participant «rav-hisda-b-avdimi» = true ∧
     participant «ezekiel» = true) ∧
    (((words.drop 14).take 5 = ["ארזים", "לא", "עממוהו", "בגן", "אלהים"]) ∧
    (ayinReading true a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DimmedOrDarkenedLight
