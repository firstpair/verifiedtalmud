import VerifiedTalmud.Catalog
/-! 26a:12. The two modes in the aligned explanation concern movable property. Payment supplies the Torah-law rule. The answer takes the Mishnah to present the rabbinic enactment concerning pulling. The two statements concern different levels. -/
namespace Talmud.MoneyAndTheScopeOfTheMishnah
open Catalog

def words : List String := ["ולר'", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "מאי", "איכא", "למימר", "תנא", "תקנתא", "דרבנן", "קתני:"]

inductive Mode where | money | pulling deriving DecidableEq
abbrev taught (rabbinic : Bool) := if rabbinic then Mode.pulling else Mode.money

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ולר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["דבר", "תורה", "מעות", "קונות"]) ∧
    (taught false = .money) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["תנא", "תקנתא", "דרבנן", "קתני:"]) ∧
    (taught true = .pulling ∧ taught true ≠ taught false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyAndTheScopeOfTheMishnah
