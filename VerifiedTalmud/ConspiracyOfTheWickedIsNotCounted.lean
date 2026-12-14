import VerifiedTalmud.Catalog
/-! 26a:21–23. Shebna taught thirteen myriads and Hezekiah eleven, so Shebna’s camp was the larger. A conspiracy of the wicked is not counted: Shebna’s camp, who surrendered to Sennacherib, counts for nothing against Hezekiah’s. -/
namespace Talmud.ConspiracyOfTheWickedIsNotCounted
open Catalog

def paragraph21 : List String := ["מאי", "קשר", "רשעים", "שבנא", "הוה", "דריש", "בתליסר", "רבוותא", "חזקיה", "הוה", "דריש", "בחד", "סר", "רבוותא"]
def paragraph22 : List String := ["כי", "אתא", "סנחריב", "וצר", "עלה", "דירושלים", "כתב", "שבנא", "פתקא", "שדא", "בגירא", "שבנא", "וסיעתו", "השלימו", "חזקיה", "וסיעתו", "לא", "השלימו", "שנאמר", "(תהלים", "יא,", "ב)", "כי", "הנה", "הרשעים", "ידרכון", "קשת", "כוננו", "חצם", "על", "יתר"]
def paragraph23 : List String := ["הוה", "קא", "מסתפי", "חזקיה", "אמר", "דילמא", "חס", "ושלום", "נטיה", "דעתיה", "דקוב\"ה", "בתר", "רובא", "כיון", "דרובא", "מימסרי", "אינהו", "נמי", "מימסרי", "בא", "נביא", "ואמר", "לו", "(ישעיהו", "ח,", "יב)", "לא", "תאמרון", "קשר", "לכל", "אשר", "יאמר", "העם", "הזה", "קשר", "כלומר", "קשר", "רשעים", "הוא", "וקשר", "רשעים", "אינו", "מן", "המנין"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev counted (wicked : Bool) (n : Nat) : Nat := if wicked then 0 else n
abbrev majorityWithShebna (shebna hezekiah : Nat) : Bool := hezekiah < shebna

def inPassage (p : Person) : Bool :=
  if p = «shevna» then decide ((words.drop 3).take 3 = ["שבנא", "הוה", "דריש"]) else
  if p = «hezekiah» then decide ((words.drop 8).take 3 = ["חזקיה", "הוה", "דריש"]) else
  if p = «sennacherib» then decide ((words.drop 14).take 3 = ["כי", "אתא", "סנחריב"]) else
  false

theorem textualCase  :
    (inPassage «shevna» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 3).take 11 = ["שבנא", "הוה", "דריש", "בתליסר", "רבוותא", "חזקיה", "הוה", "דריש", "בחד", "סר", "רבוותא"]) ∧
    (majorityWithShebna 13 11 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shevna» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 84).take 5 = ["וקשר", "רשעים", "אינו", "מן", "המנין"]) ∧
    (counted true 13 = 0 ∧ counted false 11 = 11 ∧ counted true 13 < counted false 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConspiracyOfTheWickedIsNotCounted
