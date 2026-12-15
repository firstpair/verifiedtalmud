import VerifiedTalmud.Catalog
/-! 26b:19–20. First flag: some people eat the fruit as it is; second: everyone does. Designation shows his intent only when the fruit is fit for some and not for others. First flag: raw beans are fit for chewing at the outset; second: they were put in the pot and so pushed aside until cooked. -/
namespace Talmud.FitThenPushedAside
open Catalog

def paragraph19 : List String := ["לא", "צריכא", "דאחזו", "ולא", "אחזו", "דאיכא", "אינשי", "דאכלי", "ואיכא", "אינשי", "דלא", "אכלי", "אזמין", "גלי", "דעתיה", "לא", "אזמין", "לא", "גלי", "דעתיה"]
def paragraph20 : List String := ["אמר", "רבי", "זירא", "ת\"ש", "מפולין", "ועדשים", "דהא", "פולין", "ועדשים", "מעיקרא", "חזו", "לכוס", "שדינהו", "בקדרה", "אדחו", "להו"]

def words : List String := paragraph19 ++ paragraph20
abbrev needsDesignation (partlyFit fullyFit : Bool) : Bool := partlyFit && !fullyFit
abbrev pushedAside (fitAtStart inPot : Bool) : Bool := fitAtStart && inPot

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 22).take 1 = ["זירא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 5).take 7 = ["דאיכא", "אינשי", "דאכלי", "ואיכא", "אינשי", "דלא", "אכלי"]) ∧
    (needsDesignation true false = true ∧ needsDesignation true true = false ∧ needsDesignation false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 5 = ["פולין", "ועדשים", "מעיקרא", "חזו", "לכוס"]) ∧
    (pushedAside true true = true ∧ pushedAside true false = false ∧ pushedAside false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FitThenPushedAside
