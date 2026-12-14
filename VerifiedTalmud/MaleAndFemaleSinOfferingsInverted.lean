import VerifiedTalmud.Catalog
/-! 82a:7–8. The plain word covers only an individual’s offering; “every sin-offering” adds the communal one, which the second flag marks. Only the individual female sin-offering; the male needs “and every sin-offering”. -/
namespace Talmud.MaleAndFemaleSinOfferingsInverted
open Catalog

def paragraph7 : List String := ["אמר", "לו", "רבי", "יוסי", "הגלילי", "אפילו", "אתה", "מרבה", "כל", "היום", "כולו", "איני", "שומע", "לך", "אלא", "חטאת", "אין", "לי", "אלא", "חטאת", "יחיד", "חטאת", "צבור", "מנין", "ת\"ל", "כל", "חטאת", "ואין", "לי", "אלא", "חטאת", "זכר;", "חטאת", "נקבה", "מנין", "ת\"ל", "וכל"]
def paragraph8 : List String := ["כלפי", "לייא", "אלא", "ה\"ק", "אין", "לי", "אלא", "חטאת", "נקבה", "חטאת", "זכר", "מנין", "ת\"ל", "וכל", "חטאת"]

def words : List String := paragraph7 ++ paragraph8
abbrev fromPlainWord (female communal : Bool) := female && !communal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 6 = ["חטאת", "צבור", "מנין", "ת\"ל", "כל", "חטאת"]) ∧
    (fromPlainWord f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 41).take 5 = ["אין", "לי", "אלא", "חטאת", "נקבה"]) ∧
    (fromPlainWord true c = !c ∧ fromPlainWord false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MaleAndFemaleSinOfferingsInverted
