import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18b:8. Yom Kippur would divide the two olive-bulks once, giving two sin-offerings. The flags mark knowledge of doubt between the acts and Yom Kippur standing in place of a provisional guilt-offering. Either would divide by Abaye’s rule; Rava bar Ḥanan raises the second. -/
namespace Talmud.YomKippurBetweenTwoOliveBulks
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "בר", "חנן", "לאביי", "ולדידך", "דאמרת", "ידיעות", "ספק", "מחלקות", "לחטאות", "אלא", "מעתה", "אכל", "כזית", "חלב", "לפני", "יום", "הכיפורים", "וכזית", "חלב", "אחר", "יום", "הכיפורים", "ויוה\"כ", "במקום", "אשם", "תלוי", "קאי", "הכי", "נמי", "דמביא", "שתי", "חטאות"]

abbrev sinOfferings (divisions : Nat) : Nat := divisions + 1
abbrev divides (knewOfDoubt yomKippurAsDoubt : Bool) : Bool := knewOfDoubt || yomKippurAsDoubt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-b-hanan» then decide ((words.drop 2).take 3 = ["רבא", "בר", "חנן"]) else
  false

theorem textualCase (d : Nat) :
    (participant «rava-b-hanan» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 14).take 11 = ["אכל", "כזית", "חלב", "לפני", "יום", "הכיפורים", "וכזית", "חלב", "אחר", "יום", "הכיפורים"]) ∧
    (d = 1 → sinOfferings d = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold sinOfferings
  omega

theorem consequence (k y : Bool) :
    (participant «rava-b-hanan» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 25).take 5 = ["ויוה\"כ", "במקום", "אשם", "תלוי", "קאי"]) ∧
    (divides k y = false ↔ k = false ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> cases y <;> decide

end Talmud.YomKippurBetweenTwoOliveBulks
