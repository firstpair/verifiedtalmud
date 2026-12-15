import VerifiedTalmud.Catalog
/-! 3b:6. The heading groups the wife’s daughter and the two granddaughter cases without identifying the relatives themselves. Represent Shabbat and idolatry by their own headings. The grouping argument concerns enumeration alone. -/
namespace Talmud.HeadingsAndEnumeratedCases
open Catalog

def words : List String := ["והאיכא", "בת", "אשתו", "ובת", "בתה", "ובת", "בנה", "דכתיבא", "ולא", "קתני", "אלא", "שם", "אשה", "ובתה", "קתני", "ה\"נ", "שם", "שבת", "ושם", "עבודת", "כוכבים", "קתני"]

inductive CaseKind where | daughter | daughtersChild | sonsChild | sabbath | idolatry deriving DecidableEq
open CaseKind
abbrev heading : CaseKind → Nat | sabbath => 1 | idolatry => 2 | _ => 0

theorem textualCase  :
    ((words.drop 1).take 6 = ["בת", "אשתו", "ובת", "בתה", "ובת", "בנה"] ∧
     (words.drop 10).take 5 = ["אלא", "שם", "אשה", "ובתה", "קתני"]) ∧
    (daughter ≠ daughtersChild ∧ heading daughter = heading daughtersChild ∧ heading daughter = heading sonsChild) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : CaseKind) :
    ((words.drop 15).take 7 = ["ה\"נ", "שם", "שבת", "ושם", "עבודת", "כוכבים", "קתני"]) ∧
    ((heading k ≠ heading daughter) ↔ k = sabbath ∨ k = idolatry) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HeadingsAndEnumeratedCases
