import VerifiedTalmud.Catalog
/-! 24b:12–13. He was the Nasi and many people were always with him. The first flag marks the presence of many, the second making them in order to learn. ר״ג here is Rabban Gamliel of Yavne, who showed witnesses the moon images. He made them in order to learn, and Scripture permits learning in order to understand and to teach. -/
namespace Talmud.MoonImagesInTheNasisHouse
open Catalog

def paragraph12 : List String := ["והא", "ר\"ג", "יחיד", "הוא", "כיון", "דנשיא", "הוא", "שכיחי", "רבים", "גביה", "איבעית", "אימא", "דפרקים", "הוה"]
def paragraph13 : List String := ["ואיבעית", "אימא", "להתלמד", "עבד", "וכתיב", "(דברים", "יח,", "ט)", "לא", "תלמד", "לעשות", "אבל", "אתה", "למד", "להבין", "ולהורות:"]

def words : List String := paragraph12 ++ paragraph13
abbrev imagesAllowed (manyPresent forLearning : Bool) : Bool := manyPresent || forLearning

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 4).take 6 = ["כיון", "דנשיא", "הוא", "שכיחי", "רבים", "גביה"]) ∧
    (imagesAllowed true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 25).take 4 = ["אבל", "אתה", "למד", "להבין"]) ∧
    (imagesAllowed false true = true ∧ imagesAllowed false false = false ∧ imagesAllowed m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MoonImagesInTheNasisHouse
