import VerifiedTalmud.Catalog
/-! 13b:20–21. The flag records that the transgression is avoided by refraining from action. Commandments that require a positive act fall outside. Ravina’s alternative begins in the next paragraph, and he is not modeled. -/
namespace Talmud.SitAndRefrainComparison
open Catalog

def paragraph20 : List String := ["התם", "לאו", "היינו", "טעמא", "אלא", "משום", "דאיתקש", "כל", "התורה", "כולה", "לעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "שב", "ואל", "תעשה", "אף", "כל", "שב", "ואל", "תעשה", "לאפוקי", "הני", "דקום", "עשה"]
def paragraph21 : List String := ["רבינא", "אמר", "לעולם"]

def words : List String := paragraph20 ++ paragraph21
abbrev included (passive : Bool) := passive

theorem textualCase (p : Bool) :
    ((words.drop 12).take 11 = ["מה", "עבודת", "כוכבים", "שב", "ואל", "תעשה", "אף", "כל", "שב", "ואל", "תעשה"]) ∧
    (included p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 23).take 4 = ["לאפוקי", "הני", "דקום", "עשה"]) ∧
    (included p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SitAndRefrainComparison
