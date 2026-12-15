import VerifiedTalmud.Catalog
/-! 53b:7–8. The flags mark that a proof was found and that only the alef reading is admitted. The question: is the word spelled with alef or ayin? Same flags. Rav Ḥisda bar Avdimi (no catalog entry) cites “the cedars did not darken it”, spelled with ayin; the proof settles it. -/
namespace Talmud.DimmedOrDarkenedLight
open Catalog

def paragraph7 : List String := ["איבעיא", "להו", "אוממות", "או", "עוממות"]
def paragraph8 : List String := ["ת\"ש", "דאמר", "רב", "חסדא", "בר", "אבדימי", "(יחזקאל", "לא,", "ח)", "ארזים", "לא", "עממוהו", "בגן", "אלהים"]

def words : List String := paragraph7 ++ paragraph8
abbrev ayinReading (proofFound alefOnly : Bool) : Bool := proofFound || !alefOnly

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["איבעיא", "להו", "אוממות", "או", "עוממות"]) ∧
    (ayinReading false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 14).take 5 = ["ארזים", "לא", "עממוהו", "בגן", "אלהים"]) ∧
    (ayinReading true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DimmedOrDarkenedLight
