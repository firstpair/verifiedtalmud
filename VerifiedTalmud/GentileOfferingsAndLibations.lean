import VerifiedTalmud.Catalog
/-! 45a:14–16. The teaching adds that a gentile’s burnt offering still requires libations. The derivation from teruma covers only sanctity of the object itself, so gifts for Temple upkeep remain subject to misuse. Rabbi Yose is stringent in all. -/
namespace Talmud.GentileOfferingsAndLibations
open Catalog

def paragraph14 : List String := ["ואין", "מביאין", "נסכים:", "תנו", "רבנן", "(במדבר", "טו,", "יג)", "אזרח", "אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים", "יכול", "לא", "תהא", "עולתו", "טעונה", "נסכים", "ת\"ל", "ככה:"]
def paragraph15 : List String := ["אמר", "רבי", "יוסי", "רואה", "אני", "בכולן", "להחמיר", "בד\"א", "בקדשי", "מזבח", "כו':", "מ\"ט"]
def paragraph16 : List String := ["קסבר", "כי", "גמרה", "מעילה", "חט", "חט", "מתרומה", "דומיא", "דתרומה", "דקדישא", "קדושת", "הגוף", "אבל", "קדושת", "בדק", "הבית", "דקדושת", "דמים", "לא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev bringsLibationsAlone (citizen : Bool) := citizen
abbrev exemptFromMisuse (altarOffering : Bool) := altarOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 26).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 8 = ["אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים"]) ∧
    (bringsLibationsAlone c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 49).take 7 = ["אבל", "קדושת", "בדק", "הבית", "דקדושת", "דמים", "לא"]) ∧
    (exemptFromMisuse a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentileOfferingsAndLibations
