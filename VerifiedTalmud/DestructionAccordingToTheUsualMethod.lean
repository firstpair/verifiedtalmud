import VerifiedTalmud.Catalog
/-! 33b:17. Passover leaven and impure teruma are assigned burning. For orla and vineyard mixtures the usual treatment controls, with false denoting burial in this comparison. Here either improper time or improper place supplies a stated ground for burning. Consider just these two grounds. -/
namespace Talmud.DestructionAccordingToTheUsualMethod
open Catalog

def words : List String := ["ואלו", "הן", "הנשרפין", "חמץ", "בפסח", "ישרף", "ותרומה", "טמאה", "והערלה", "וכלאי", "הכרם", "את", "שדרכן", "לשרוף", "ישרוף", "ואת", "שדרכן", "להקבר", "יקבר", "ומדליקין", "בפת", "ובשמן", "של", "תרומה", "כל", "הקדשים", "שנשחטו", "חוץ", "לזמנן", "וחוץ", "למקומן", "הרי", "אלו", "ישרפו"]

abbrev burn937 (fixedBurn usualBurn : Bool) := fixedBurn || usualBurn

theorem textualCase (usual : Bool) :
    ((words.drop 3).take 5 = ["חמץ", "בפסח", "ישרף", "ותרומה", "טמאה"] ∧
     (words.drop 11).take 8 = ["את", "שדרכן", "לשרוף", "ישרוף", "ואת", "שדרכן", "להקבר", "יקבר"]) ∧
    (burn937 false usual = usual ∧ burn937 true usual = true) := by
  refine ⟨by decide, ?_⟩
  cases usual <;> decide

theorem consequence (time place : Bool) :
    ((words.drop 24).take 10 = ["כל", "הקדשים", "שנשחטו", "חוץ", "לזמנן", "וחוץ", "למקומן", "הרי", "אלו", "ישרפו"]) ∧
    (burn937 (time || place) false = true ↔ time = true ∨ place = true) := by
  refine ⟨by decide, ?_⟩
  cases time <;> cases place <;> decide

end Talmud.DestructionAccordingToTheUsualMethod
