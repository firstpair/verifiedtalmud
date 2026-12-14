import VerifiedTalmud.Catalog
/-! 62b:10–12. The first flag is a grave sin; the second mere indecency, which alone would not merit leading the exile. They exchanged wives, a grave sin that merits exile at the head of the exiles. -/
namespace Talmud.ExiledAtTheHeadOfTheExiles
open Catalog

def paragraph10 : List String := ["(עמוס", "ו,", "ד)", "השוכבים", "על", "מטות", "שן", "וסרוחים", "על", "ערשותם", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "מלמד", "שהיו", "משתינין", "מים", "בפני", "מטותיהן", "ערומים"]
def paragraph11 : List String := ["מגדף", "בה", "ר'", "אבהו", "אי", "הכי", "היינו", "דכתיב", "(עמוס", "ו,", "ז)", "לכן", "עתה", "יגלו", "בראש", "גולים", "משום", "דמשתינין", "מים", "בפני", "מטותיהם", "ערומים", "יגלו", "בראש", "גולים"]
def paragraph12 : List String := ["אלא", "א\"ר", "אבהו", "אלו", "בני", "אדם", "שהיו", "אוכלים", "ושותים", "זה", "עם", "זה", "ודובקין", "מטותיהן", "זו", "בזו", "ומחליפין", "נשותיהן", "זה", "עם", "זה", "ומסריחין", "ערסותם", "בשכבת", "זרע", "שאינו", "שלהן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev exiledFirst (graveSin indecency : Bool) := graveSin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 11).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 25).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 7 = ["מלמד", "שהיו", "משתינין", "מים", "בפני", "מטותיהן", "ערומים"]) ∧
    (exiledFirst false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 53).take 8 = ["שהיו", "אוכלים", "ושותים", "זה", "עם", "זה", "ודובקין", "מטותיהן"]) ∧
    (exiledFirst true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ExiledAtTheHeadOfTheExiles
