import VerifiedTalmud.Catalog
/-! 118a:15–17. The first flag marks eating. The inference from the verse permits it in every place that one sees. The challenge reads the first verse as permitting slaughter. Rabbi Yannai’s second verse, the third flag, places all the service where the offering is burned. -/
namespace Talmud.EatingWithinSightOfShiloh
open Catalog

def paragraph15 : List String := ["קדשי", "קדשים:", "מנא", "הני", "מילי", "א\"ר", "אושעיא", "דאמר", "קרא", "(דברים", "יב,", "יג)", "השמר", "לך", "פן", "תעלה", "עולותיך", "בכל", "מקום", "אשר", "(אתה)", "תראה", "בכל", "מקום", "אשר", "תראה", "אי", "אתה", "מעלה", "אבל", "אתה", "אוכל", "בכל", "מקום", "שאתה", "רואה"]
def paragraph16 : List String := ["אימא", "בכל", "מקום", "שאתה", "רואה", "אי", "אתה", "מעלה", "אבל", "אתה", "זובח", "בכל", "מקום", "שתראה"]
def paragraph17 : List String := ["א\"ר", "ינאי", "אמר", "קרא", "(דברים", "יב,", "יד)", "שם", "תעלה", "ושם", "תעשה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev withinSight (eating slaughtering secondVerse : Bool) := eating || (slaughtering && !secondVerse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 3 = ["אושעיא", "דאמר", "קרא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 51).take 3 = ["ינאי", "אמר", "קרא"]) else
  false

theorem textualCase (s v : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 26).take 10 = ["אי", "אתה", "מעלה", "אבל", "אתה", "אוכל", "בכל", "מקום", "שאתה", "רואה"]) ∧
    (withinSight true s v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence (s v : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 44).take 6 = ["אבל", "אתה", "זובח", "בכל", "מקום", "שתראה"] ∧
     (words.drop 57).take 4 = ["שם", "תעלה", "ושם", "תעשה"]) ∧
    (withinSight false s v = true ↔ s = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.EatingWithinSightOfShiloh
