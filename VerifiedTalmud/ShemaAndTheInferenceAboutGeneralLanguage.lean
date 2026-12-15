import VerifiedTalmud.Catalog
/-! 13a:32–33. Model the question about Rabbi’s reading. Hear supplies a possible local permission and retain overrides that permission. With the competing word hear present, adding the retention clause changes the result under either general default. -/
namespace Talmud.ShemaAndTheInferenceAboutGeneralLanguage
open Catalog

def paragraph32 : List String := ["למימרא", "דסבר", "רבי", "דכל", "התורה", "כולה", "בכל", "לשון", "נאמרה", "דאי", "סלקא", "דעתך", "בלשון", "הקודש", "נאמרה", "והיו", "דכתב", "רחמנא", "למה", "לי"]
def paragraph33 : List String := ["איצטריך", "משום", "דכתיב", "שמע"]

def words : List String := paragraph32 ++ paragraph33
abbrev teacher := «rabi»
abbrev anyLanguage (general hear retain : Bool) := (general || hear) && !retain

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 11 = ["דאי", "סלקא", "דעתך", "בלשון", "הקודש", "נאמרה", "והיו", "דכתב", "רחמנא", "למה", "לי"]) ∧
    (teacher = «rabi» ∧ (anyLanguage false h false ≠ anyLanguage false h true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["איצטריך", "משום", "דכתיב", "שמע"]) ∧
    (anyLanguage g true false = true ∧ anyLanguage g true true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ShemaAndTheInferenceAboutGeneralLanguage
