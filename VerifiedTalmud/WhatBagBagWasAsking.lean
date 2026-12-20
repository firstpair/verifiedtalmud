import VerifiedTalmud.Catalog
import VerifiedTalmud.TheRevisedArgumentForTheCanopy
/-! 10b:13, 10b:14, 10b:15. On Ravina’s account Yoḥanan ben Bag Bag already accepts eligibility. As in the earlier discussion, with entitlement fixed, actual permission remains sensitive to a rabbinic restriction. Distinguish Ravina’s formulation of the exchange with Rabbi Yehuda ben Beteira from the earlier appeal to Ulla’s concern about sharing. In a test allowing either ground, removing one changes the outcome only when the other is absent. Grant the favorable conclusion of the argument from monetary acquisition. Applying the Sages’ restriction then blocks actual eating under either answer to that argument. -/
namespace Talmud.WhatBagBagWasAsking
open Catalog

def paragraph13 : List String := ["רבינא", "אמר", "מדאורייתא", "מיפשט", "פשיטא", "ליה", "דאכלה", "ומדרבנן", "הוא", "דשלח", "ליה"]
def paragraph14 : List String := ["והכי", "שלח", "ליה", "שמעתי", "עליך", "שאתה", "אומר", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "ולא", "חיישת", "לסימפון", "שלח", "ליה", "ואתה", "אי", "אתה", "אומר", "כן", "מוחזקני", "בך", "שאתה", "בקי", "בחדרי", "תורה", "לדרוש", "בקל", "וחומר", "אי", "אתה", "יודע"]
def paragraph15 : List String := ["ומה", "שפחה", "כנענית", "שאין", "ביאתה", "מאכילתה", "בתרומה", "כספה", "מאכילתה", "בתרומה", "ולא", "חיישינן", "לסימפון", "זו", "שביאתה", "מאכילתה", "בתרומה", "אינו", "דין", "שכספה", "מאכילתה", "בתרומה", "ולא", "ניחוש", "לסימפון", "אבל", "מה", "אעשה", "שהרי", "אמרו", "חכמים", "ארוסה", "בת", "ישראל", "אינה", "אוכלת", "בתרומה"]
def context10bp4 : List String := ["תא", "שמע", "וכבר", "שלח", "יוחנן", "בן", "בג", "בג", "אצל", "רבי", "יהודה", "בן", "בתירה", "לנציבין", "שמעתי", "עליך", "שאתה", "אומר", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "שלח", "לו", "ואתה", "אי", "אתה", "אומר", "כן", "מוחזקני", "בך", "שאתה", "בקי", "בחדרי", "תורה", "לדרוש", "בקל", "וחומר", "אי", "אתה", "יודע"]
def context10bp11 : List String := ["אבל", "מה", "אעשה", "שהרי", "אמרו", "חכמים", "אין", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "עד", "שתכנס", "לחופה", "משום", "דעולא"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15

open TheRevisedArgumentForTheCanopy
def restricted (sharing defect : Bool) := sharing || defect

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «yochanan-ben-bag-bag» then decide ((context10bp4.drop 3).take 5 = ["שלח", "יוחנן", "בן", "בג", "בג"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((context10bp4.drop 9).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  if p = «ulla» then decide ((context10bp11.drop 15).take 2 = ["משום", "דעולא"]) else
  false

theorem twoLevels (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 2).take 9 = ["מדאורייתא", "מיפשט", "פשיטא", "ליה", "דאכלה", "ומדרבנן", "הוא", "דשלח", "ליה"]) ∧
    (actuallyEats true r ≠ actuallyEats true false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem concerns (s : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 23).take 3 = ["ולא", "חיישת", "לסימפון"] ∧
     (words.drop 39).take 6 = ["לדרוש", "בקל", "וחומר", "אי", "אתה", "יודע"]) ∧
    (restricted s true ≠ restricted s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem reply (e : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 45).take 3 = ["ומה", "שפחה", "כנענית"] ∧
     (words.drop 52).take 6 = ["כספה", "מאכילתה", "בתרומה", "ולא", "חיישינן", "לסימפון"] ∧
     (words.drop 70).take 12 = ["אבל", "מה", "אעשה", "שהרי", "אמרו", "חכמים", "ארוסה", "בת", "ישראל", "אינה", "אוכלת", "בתרומה"]) ∧
    (actuallyEats e true = false ∧ actuallyEats e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhatBagBagWasAsking
