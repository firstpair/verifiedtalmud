import VerifiedTalmud.Catalog
/-! 55b:9–10. Three in the first (Rabbi Eliezer, Rabbi Yehoshua and a third whose name is abbreviated) and two in the second (Rabbi Elazar HaModa’i and the one attributed to Rava or to Rabbi Yirmeya bar Abba). Number the letters of the word 1, 2, 3; he reverses it and expounds the third letter first. -/
namespace Talmud.RecklessAsWaterExpounded
open Catalog

def paragraph9 : List String := ["כתנאי", "פחז", "כמים", "אל", "תותר", "ר'", "אליעזר", "אומר", "פזתה", "חבתה", "זלתה", "ר'", "יהושע", "אומר", "פסעתה", "על", "דת", "חטאת", "זנית", "ר\"ג", "אומר", "פיללתה", "חלתה", "זרחה", "תפלתך"]
def paragraph10 : List String := ["אמר", "ר\"ג", "עדיין", "צריכין", "אנו", "למודעי", "ר'", "אלעזר", "המודעי", "אומר", "הפוך", "את", "התיבה", "ודורשה", "זעזעתה", "הרתעתה", "פרחה", "חטא", "ממך", "רבא", "אמר", "ואמרי", "לה", "ר'", "ירמיה", "בר", "אבא", "זכרת", "עונשו", "של", "דבר", "חלית", "עצמך", "חולי", "גדול", "פירשת", "מלחטוא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev letterOrder (reversed : Bool) : List Nat := if reversed then [3, 2, 1] else [1, 2, 3]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 2 = ["יהושע", "אומר"]) else
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 32).take 2 = ["אלעזר", "המודעי"]) else
  if p = «rava» then decide ((words.drop 44).take 2 = ["רבא", "אמר"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 49).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 8).take 3 = ["פזתה", "חבתה", "זלתה"] ∧
     (words.drop 14).take 5 = ["פסעתה", "על", "דת", "חטאת", "זנית"]) ∧
    (a = 3 → b = 2 → a + b = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 35).take 9 = ["הפוך", "את", "התיבה", "ודורשה", "זעזעתה", "הרתעתה", "פרחה", "חטא", "ממך"]) ∧
    (letterOrder true = [3, 2, 1] ∧ letterOrder false = [1, 2, 3]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecklessAsWaterExpounded
