import VerifiedTalmud.Catalog
/-! 29b:7–8. The first flag marks a female’s hide, the second Rabbi Eliezer’s view. Rabbi Eliezer permits female hides, since people know the difference; plain Rabbi Eliezer of the Mishnah is taken to be Rabbi Eliezer ben Hyrcanus. The flags are as before. The first tanna fears the seller would cut away the male organ and say mice ate it, so male hides are forbidden on every view. -/
namespace Talmud.HidesOfFemalesFromTheSuspect
open Catalog

def paragraph7 : List String := ["רבי", "אליעזר", "אומר", "לוקחין", "ממנו", "עורות", "של", "נקבה:", "מאי", "טעמא", "מידע", "ידיע"]
def paragraph8 : List String := ["ות\"ק", "א\"כ", "זכר", "נמי", "חייק", "לזכרותיה", "ואמר", "עכברים", "אכלוה", "ואידך", "בי", "עכברים", "מידע", "ידיע:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayBuyHide (female followsEliezer : Bool) : Bool := female && followsEliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["רבי", "אליעזר", "אומר", "לוקחין", "ממנו", "עורות", "של"]) ∧
    (mayBuyHide true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 5 = ["חייק", "לזכרותיה", "ואמר", "עכברים", "אכלוה"]) ∧
    (mayBuyHide false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HidesOfFemalesFromTheSuspect
