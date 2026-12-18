import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88a:18. The first view gives sixty log for sixty tenths, written with a numeral letter in the text. The second view gives one log. One log regardless of the number n of tenths. -/
namespace Talmud.OilForSixtyTenths
open Catalog

def words : List String := ["אפילו", "מנחה", "של", "ס'", "עשרון", "נותן", "לה", "ס'", "לוג", "ר'", "אליעזר", "בן", "יעקב", "אומר", "אפילו", "מנחה", "של", "ס'", "עשרון", "אין", "לה", "אלא", "לוגה", "שנאמר", "(ויקרא", "יד,", "כא)", "למנחה", "ולוג", "שמן"]


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-oil» then decide ((words.drop 9).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «eliezer-ben-yaakov-oil» = true) ∧
    (((words.drop 19).take 4 = ["אין", "לה", "אלא", "לוגה"]) ∧
    (a = 60 → b = 1 → a - b = 59)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b n : Nat) :
    (participant «eliezer-ben-yaakov-oil» = true) ∧
    (((words.drop 27).take 3 = ["למנחה", "ולוג", "שמן"]) ∧
    (b = 1 → n + b = n + 1 ∧ b ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OilForSixtyTenths
