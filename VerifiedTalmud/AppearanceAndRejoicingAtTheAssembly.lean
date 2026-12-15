import VerifiedTalmud.Catalog
/-! 3a:1–2. Restrict the comparison to otherwise obligated adults in the hearing and speech cases. Read the opening continuation with the aligned explanation. Hold all other grounds for exemption fixed outside the model. -/
namespace Talmud.AppearanceAndRejoicingAtTheAssembly
open Catalog

def paragraph1 : List String := ["חייב", "בשמחה", "ואת", "שאינו", "לא", "שומע", "ולא", "מדבר", "ושוטה", "וקטן", "פטורין", "אף", "מן", "השמחה", "הואיל", "ופטורין", "מכל", "מצות", "האמורות", "בתורה", "מאי", "שנא", "לענין", "ראיה", "דפטירי", "ומאי", "שנא", "לענין", "שמחה", "דמחייבי"]
def paragraph2 : List String := ["לענין", "ראיה", "גמר", "ראיה", "ראיה", "מהקהל", "דכתיב", "(דברים", "לא,", "יב)", "הקהל", "את", "העם", "האנשים", "והנשים", "והטף", "וכתיב", "(דברים", "לא,", "יא)", "בבא", "כל", "ישראל", "לראות"]

def words : List String := paragraph1 ++ paragraph2
abbrev rejoicing (hears speaks : Bool) := hears || speaks
abbrev appearance (hears speaks : Bool) := hears && speaks

theorem textualCase (h s : Bool) :
    ((words.drop 20).take 10 = ["מאי", "שנא", "לענין", "ראיה", "דפטירי", "ומאי", "שנא", "לענין", "שמחה", "דמחייבי"] ∧
     (words.drop 30).take 6 = ["לענין", "ראיה", "גמר", "ראיה", "ראיה", "מהקהל"]) ∧
    (appearance h s ≠ rejoicing h s ↔ h ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (h s : Bool) :
    ((words.drop 2).take 6 = ["ואת", "שאינו", "לא", "שומע", "ולא", "מדבר"] ∧
     (words.drop 10).take 4 = ["פטורין", "אף", "מן", "השמחה"]) ∧
    (appearance h s = false ∧ rejoicing h s = false ↔ h = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.AppearanceAndRejoicingAtTheAssembly
