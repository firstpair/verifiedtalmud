import VerifiedTalmud.Catalog
/-! 26a:12–14. Though leprosy comes for sins, the leper’s offering is not for atonement but to permit him to eat sacred food, so Yom Kippur does not cancel it. Flags: atoned by the day, offering for permission. Rabbi Oshaya: Yom Kippur atones for sins, not for impurities, so his doubtful impurity is not atoned and he brings it. For Rabbi Elazar ben HaKappar, who calls the nazirite a sinner, the Gemara answers that the offering is to permit sacred food. Rabbi Shmuel bar Naḥmani is the catalog’s rabbi-shmuel-b-nahmani. -/
namespace Talmud.OfferingToPermitNotToAtone
open Catalog

def paragraph12 : List String := ["והא", "אמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יוחנן", "על", "ז'", "דברים", "נגעים", "באים", "(סימן", "גג\"ג", "ששל\"ץ)", "מצורע", "כי", "מייתי", "לאו", "לכפרה", "מייתי", "אלא", "לאישתרויי", "באכילת", "קדשים", "הוא"]
def paragraph13 : List String := ["אלא", "מעתה", "ספק", "נזיר", "שעבר", "עליו", "יוה\"כ", "לא", "מייתי", "קרבן", "דהא", "כפר", "יוה\"כ", "דחטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "אמר", "ר'", "אושעיא", "לכל", "חטאת", "ולא", "לכל", "טומאה"]
def paragraph14 : List String := ["ולרבי", "אלעזר", "בן", "הקפר", "דאמר", "נזיר", "חוטא", "הוא", "מאי", "איכא", "למימר", "נזיר", "כי", "קא", "מייתי", "קרבן", "לאו", "לכפרה", "מייתי", "לאשתרויי", "באכילת", "קדשים", "הוא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev stillBrings (atonedByDay forPermission : Bool) := forPermission || !atonedByDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 4 = ["ר'", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 48).take 3 = ["אמר", "ר'", "אושעיא"]) else
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 56).take 4 = ["ולרבי", "אלעזר", "בן", "הקפר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 17).take 11 = ["מצורע", "כי", "מייתי", "לאו", "לכפרה", "מייתי", "אלא", "לאישתרויי", "באכילת", "קדשים", "הוא"]) ∧
    (stillBrings a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 48).take 8 = ["אמר", "ר'", "אושעיא", "לכל", "חטאת", "ולא", "לכל", "טומאה"]) ∧
    (stillBrings false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OfferingToPermitNotToAtone
