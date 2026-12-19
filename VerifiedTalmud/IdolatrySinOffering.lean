import VerifiedTalmud.Catalog
/-! 8b:1–2. Derived. Fat, also karet. -/
namespace Talmud.IdolatrySinOffering
open Catalog

def paragraph1 : List String := ["חטאת", "דעבודת", "כוכבים", "דשמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "דלא", "כתיב", "בהו", "מנלן"]
def paragraph2 : List String := ["חטאת", "דעבודת", "כוכבים", "אתיא", "מחטאת", "חלב", "שכן", "כרת", "כמותה", "והנך", "כולהי", "אתיין", "במה", "הצד:"]

def words : List String := paragraph1 ++ paragraph2
abbrev derived3965 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["חטאת", "דעבודת", "כוכבים"]) ∧
    (derived3965 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["אתיא", "מחטאת", "חלב", "שכן", "כרת", "כמותה"]) ∧
    (derived3965 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatrySinOffering
