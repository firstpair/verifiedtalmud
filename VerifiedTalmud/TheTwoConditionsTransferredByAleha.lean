import VerifiedTalmud.Catalog
/-! 9a:3. In Rabbi Yehuda HaNasi’s comparison the two predicates describe the same offense under different states of mind. Track only the class of offenses selected for the communal discussion, with other conditions held fixed. -/
namespace Talmud.TheTwoConditionsTransferredByAleha
open Catalog

def words : List String := ["דת\"ר", "(ויקרא", "ד,", "יד)", "ונודעה", "החטאת", "אשר", "חטאו", "עליה", "רבי", "אומר", "נאמר", "כאן", "עליה", "ונאמר", "להלן", "עליה", "מה", "להלן", "דבר", "שחייבים", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כאן", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]

abbrev scope (intentionalKaret inadvertentOffering : Bool) := intentionalKaret && inadvertentOffering

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 10 = ["מה", "להלן", "דבר", "שחייבים", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]) ∧
    (scope k false = false ∧ scope false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 10 = ["אף", "כאן", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]) ∧
    (scope k h = true ↔ k = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases h <;> decide

end Talmud.TheTwoConditionsTransferredByAleha
