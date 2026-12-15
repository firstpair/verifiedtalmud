import VerifiedTalmud.Catalog
/-! 46b:12–13. The first flag marks teruma taken from poor produce for good, the second a verse that makes such teruma valid. By Torah law the bitter cucumber is proper teruma, and only the Rabbis require a second separation. “You shall bear no sin” implies that the separation is holy, for otherwise there would be no sin to bear. Without that verse, teruma from poor produce for good would not be teruma. Rabbi Ilai is taken as the Tanna rabbi-ilai-(i), the catalog entry for רבי אלעאי. -/
namespace Talmud.BitterCucumberAndRabbiIlai
open Catalog

def paragraph12 : List String := ["ולא", "צאית", "והתנן", "התורם", "קישות", "ונמצא", "מרה", "אבטיח", "ונמצאת", "סרוח", "תרומה", "ויחזור", "ויתרום", "שאני", "התם", "דמדאורייתא", "תרומה", "מעליא", "היא"]
def paragraph13 : List String := ["מדרבי", "אלעאי", "דא\"ר", "אלעאי", "מנין", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה", "שנאמר", "(במדבר", "יח,", "לב)", "ולא", "תשאו", "עליו", "חטא", "בהרימכם", "את", "חלבו", "אם", "אינו", "קדוש", "נשיאות", "חטא", "למה", "מכאן", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה"]

def words : List String := paragraph12 ++ paragraph13
abbrev isTeruma (fromPoor verseCovers : Bool) : Bool := !fromPoor || verseCovers
abbrev source : Person := «rabbi-ilai-(i)»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 19).take 2 = ["מדרבי", "אלעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 13).take 6 = ["שאני", "התם", "דמדאורייתא", "תרומה", "מעליא", "היא"]) ∧
    (isTeruma true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 45).take 3 = ["נשיאות", "חטא", "למה"]) ∧
    (source = «rabbi-ilai-(i)» ∧ isTeruma true false = false ∧ isTeruma false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BitterCucumberAndRabbiIlai
