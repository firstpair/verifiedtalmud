import VerifiedTalmud.Catalog
/-! 34b:1. The answer to Rabbi Eliezer begins across the page. Model Rabbi Yehoshua’s statement for someone who ate third-degree ordinary food kept at the teruma standard. A second degree in this test arises specifically toward sacred food. Rabbi Zeira transmits through Rabbi Asi and Rabbi Yoḥanan in Rabbi Yannai’s name. Compare applying the result also to ordinary food prepared at the sacred standard with the proposed restriction. The two models differ for exactly one preparation and target pair. -/
namespace Talmud.PurityMeasuredAgainstSacredFood
open Catalog

def words : List String := ["טומאה", "היא", "אצל", "הקדש"]
def context34ap5 : List String := ["מאן", "חבריא", "רבה", "בר", "בר", "חנה", "היא", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מאי", "אהדרי", "רבי", "אליעזר", "ורבי", "יהושע", "להדדי"]
def context34bp2 : List String := ["אמר", "רבי", "זירא", "א\"ר", "אסי", "א\"ר", "יוחנן", "א\"ר", "ינאי", "האוכל", "שלישי", "של", "חולין", "שנעשו", "על", "טהרת", "הקדש", "נעשה", "גופו", "שני", "לקדש"]
def context34ap12 : List String := ["אמר", "לו", "אף", "אני", "לא", "אמרתי", "אלא", "בתרומה", "שטהרתה"]
def context34bp3 : List String := ["איתיביה", "רבי", "זירא", "לרבי", "אסי", "שלישי", "שני", "לקדש", "ואין", "שני", "לתרומה", "בחולין", "שנעשו", "על", "טהרת", "תרומה", "על", "טהרת", "תרומה", "אין", "על", "טהרת", "הקדש", "לא"]


def secondDegree (terumaStandard sacredTarget extend : Bool) := sacredTarget && (terumaStandard || extend)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context34ap5.drop 18).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context34ap5.drop 16).take 2 = ["רבי", "אליעזר"]) else
  if p = «rav-zera» then decide ((context34bp2.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-assi» then decide ((context34bp2.drop 4).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context34bp2.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((context34bp2.drop 8).take 1 = ["ינאי"]) else
  false

theorem relative (target : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context34ap12.drop 2).take 7 = ["אף", "אני", "לא", "אמרתי", "אלא", "בתרומה", "שטהרתה"] ∧
     (words.drop 0).take 4 = ["טומאה", "היא", "אצל", "הקדש"]) ∧
    (secondDegree true target false = target ∧ secondDegree true target true = target) := by
  refine ⟨by decide, ?_⟩
  cases target <;> decide

theorem challenge (teruma sacred : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (context34bp3.drop 16).take 8 = ["על", "טהרת", "תרומה", "אין", "על", "טהרת", "הקדש", "לא"] ∧
     (words.drop 0).take 4 = ["טומאה", "היא", "אצל", "הקדש"]) ∧
    (secondDegree teruma sacred true ≠ secondDegree teruma sacred false ↔ teruma = false ∧ sacred = true) := by
  refine ⟨by decide, ?_⟩
  cases teruma <;> cases sacred <;> decide

end Talmud.PurityMeasuredAgainstSacredFood
