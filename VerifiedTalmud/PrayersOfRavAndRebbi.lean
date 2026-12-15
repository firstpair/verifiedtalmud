import VerifiedTalmud.Catalog
/-! 16b:22–23. The flags mark long life and a life of peace, the first two items of Rav’s list. His request is fulfilled only with both. The flags mark rescue from arrogant people and from arrogance itself. Rebbi (Rabbi Yehuda HaNasi) asks for both. -/
namespace Talmud.PrayersOfRavAndRebbi
open Catalog

def paragraph22 : List String := ["רב", "בתר", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתתן", "לנו", "חיים", "ארוכים", "חיים", "של", "שלום", "חיים", "של", "טובה", "חיים", "של", "ברכה", "חיים", "של", "פרנסה", "חיים", "של", "חלוץ", "עצמות", "חיים", "שיש", "בהם", "יראת", "חטא", "חיים", "שאין", "בהם", "בושה", "וכלימה", "חיים", "של", "עושר", "וכבוד", "חיים", "שתהא", "בנו", "אהבת", "תורה", "ויראת", "שמים", "חיים", "שתמלא", "לנו", "את", "כל", "משאלות", "לבנו", "לטובה."]
def paragraph23 : List String := ["רבי", "בתר", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "ואלהי", "אבותינו", "שתצילנו", "מעזי", "פנים", "ומעזות", "פנים", "מאדם", "רע", "ומפגע", "רע", "מיצר", "רע", "מחבר", "רע", "משכן", "רע", "ומשטן", "המשחית", "ומדין", "קשה", "ומבעל", "דין", "קשה", "בין", "שהוא", "בן", "ברית", "בין", "שאינו", "בן", "ברית"]

def words : List String := paragraph22 ++ paragraph23
abbrev grants (longLife peace : Bool) : Bool := longLife && peace
abbrev rescued (fromArrogant fromArrogance : Bool) : Bool := fromArrogant && fromArrogance

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «rabi» then decide ((words.drop 59).take 1 = ["רבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 4 = ["שתתן", "לנו", "חיים", "ארוכים"]) ∧
    (grants true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 71).take 5 = ["שתצילנו", "מעזי", "פנים", "ומעזות", "פנים"]) ∧
    (rescued true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PrayersOfRavAndRebbi
