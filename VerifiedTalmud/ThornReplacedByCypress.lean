import VerifiedTalmud.Catalog
/-! 10b:19–22. The thorn is Haman, who made himself an idol; the cypress (berosh) is Mordecai, called the chief (rosh) of spices. She is the son’s daughter of Nebuchadnezzar, who burned (saraf) the covering (refida) of the Temple. -/
namespace Talmud.ThornReplacedByCypress
open Catalog

def paragraph19 : List String := ["רבי", "שמואל", "בר", "נחמני", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא", "(ישעיהו", "נה,", "יג)", "תחת", "הנעצוץ", "יעלה", "ברוש", "ותחת", "הסרפד", "יעלה", "הדס"]
def paragraph20 : List String := ["תחת", "הנעצוץ", "תחת", "המן", "הרשע", "שעשה", "עצמו", "ע\"ז", "דכתיב", "(ישעיהו", "ז,", "יט)", "ובכל", "הנעצוצים", "ובכל", "הנהלולים"]
def paragraph21 : List String := ["יעלה", "ברוש", "זה", "מרדכי", "שנקרא", "ראש", "לכל", "הבשמים", "שנאמר", "(שמות", "ל,", "כג)", "ואתה", "קח", "לך", "בשמים", "ראש", "מר", "דרור", "ומתרגמינן", "מרי", "דכי"]
def paragraph22 : List String := ["תחת", "הסרפד", "תחת", "ושתי", "הרשעה", "בת", "בנו", "של", "נבוכדנצר", "הרשע", "ששרף", "רפידת", "בית", "ה'", "דכתיב", "(שיר", "השירים", "ג,", "י)", "רפידתו", "זהב"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev replacedBy (p : Person) : Option Person := if p = «haman» then some «mordekhai» else none
abbrev grandfather (p : Person) : Option Person := if p = «vashti» then some «nebuchadnezzar» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 5 = ["רבי", "שמואל", "בר", "נחמני", "פתח"]) else
  if p = «haman» then decide ((words.drop 23).take 3 = ["תחת", "המן", "הרשע"]) else
  if p = «mordekhai» then decide ((words.drop 39).take 2 = ["זה", "מרדכי"]) else
  if p = «vashti» then decide ((words.drop 61).take 2 = ["תחת", "ושתי"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 66).take 3 = ["של", "נבוכדנצר", "הרשע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «vashti» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 37).take 4 = ["יעלה", "ברוש", "זה", "מרדכי"]) ∧
    (replacedBy «haman» = some «mordekhai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «vashti» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 62).take 7 = ["ושתי", "הרשעה", "בת", "בנו", "של", "נבוכדנצר", "הרשע"]) ∧
    (grandfather «vashti» = some «nebuchadnezzar») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThornReplacedByCypress
