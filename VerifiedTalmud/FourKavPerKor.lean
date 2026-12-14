import VerifiedTalmud.Catalog
/-! 105b:12–13. A kor is thirty seah of six kav each, one hundred and eighty kav. The report is in the name of Rabbi Elazar, or some say Rabbi Yoḥanan; Rabbi Elazar is taken as Rabbi Elazar ben Pedat. Ravin’s wording answers that the kor is of seed. The question of sowing by hand or by oxen is left standing. -/
namespace Talmud.FourKavPerKor
open Catalog

def paragraph12 : List String := ["וכמה", "כדי", "נפילה", "כי", "אתא", "רב", "דימי", "אמר", "ר'", "אלעזר", "ואיתימא", "ר'", "יוחנן", "ארבעת", "קבין", "לכור", "בעי", "רבי", "ירמיה", "לכור", "זרע", "או", "לכור", "תבואה", "למפולת", "יד", "או", "למפולת", "שוורים"]
def paragraph13 : List String := ["ת\"ש", "דכי", "אתי", "רבין", "א\"ר", "אבוה", "א\"ר", "אלעזר", "ואמרי", "לה", "אמר", "ר'", "יוחנן", "ארבעת", "קבין", "לכור", "זרע", "ועדיין", "תיבעי", "לך", "למפולת", "יד", "או", "למפולת", "שוורים", "תיקו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev settled (seedOrCrop handOrOxen : Bool) := seedOrCrop && handOrOxen

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 3 = ["אתא", "רב", "דימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["אלעזר", "ואיתימא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["יוחנן", "ארבעת", "קבין"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 3 = ["בעי", "רבי", "ירמיה"]) else
  if p = «ravin» then decide ((words.drop 31).take 2 = ["אתי", "רבין"]) else
  false

theorem textualCase (k f : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 13).take 3 = ["ארבעת", "קבין", "לכור"]) ∧
    (k = 180 → f = 4 → 45 * f = k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 46).take 8 = ["ועדיין", "תיבעי", "לך", "למפולת", "יד", "או", "למפולת", "שוורים"]) ∧
    (settled true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FourKavPerKor
