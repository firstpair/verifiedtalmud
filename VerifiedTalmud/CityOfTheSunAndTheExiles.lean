import VerifiedTalmud.Catalog
/-! 110a:2–3. The City of the Sun, which will be destroyed, is one of the five cities. The model adds it to the four others. The flags mark the Babylonian exile and a settled mind. Rav Huna: those exiles are at ease like sons; the others, not at ease, are like daughters. -/
namespace Talmud.CityOfTheSunAndTheExiles
open Catalog

def paragraph2 : List String := ["(ישעיהו", "יט,", "יח)", "עיר", "ההרס", "יאמר", "לאחת", "מאי", "עיר", "ההרס", "יאמר", "לאחת", "כדמתרגם", "רב", "יוסף", "קרתא", "דבית", "שמש", "דעתיד", "למיחרב", "איתאמר", "דהיא", "חדא", "מנהון", "וממאי", "דעיר", "ההרס", "לישנא", "דשימשא", "היא", "דכתיב", "(איוב", "ט,", "ז)", "האומר", "לחרס", "ולא", "יזרח"]
def paragraph3 : List String := ["(ישעיהו", "מג,", "ו)", "הביאי", "בני", "מרחוק", "ובנותי", "מקצה", "הארץ", "הביאי", "בני", "מרחוק", "אמר", "רב", "הונא", "אלו", "גליות", "של", "בבל", "שדעתן", "מיושבת", "עליהן", "כבנים", "ובנותי", "מקצה", "הארץ", "אלו", "גליות", "של", "שאר", "ארצות", "שאין", "דעתן", "מיושבת", "עליהן", "כבנות"]

def words : List String := paragraph2 ++ paragraph3
abbrev cities (sunCity others : Nat) : Nat := sunCity + others
abbrev likeSons (babylonian settledMind : Bool) := babylonian && settledMind

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 2 = ["רב", "יוסף"]) else
  if p = «rav-huna» then decide ((words.drop 51).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 5 = ["קרתא", "דבית", "שמש", "דעתיד", "למיחרב"]) ∧
    (cities 1 4 = 5 ∧ cities 1 n = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold cities
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 57).take 4 = ["שדעתן", "מיושבת", "עליהן", "כבנים"]) ∧
    (likeSons true true = true ∧ likeSons b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CityOfTheSunAndTheExiles
