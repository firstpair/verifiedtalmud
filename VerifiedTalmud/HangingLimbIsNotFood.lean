import VerifiedTalmud.Catalog
/-! 129a:15–17. Food is only what one may feed to others; a limb hanging from a living animal may not be fed to anyone. The second flag marks the hanging limb. Rabbi Shimon is cited by abbreviation and is not named. It imparts food impurity in place once rendered susceptible; the second flag marks that preparation. -/
namespace Talmud.HangingLimbIsNotFood
open Catalog

def paragraph15 : List String := ["מה", "נפשך", "אי", "מיתה", "עושה", "ניפול", "ליטמא", "משום", "אבר", "מן", "החי", "אי", "אין", "מיתה", "עושה", "ניפול", "ליטמא", "משום", "אבר", "מן", "הנבלה"]
def paragraph16 : List String := ["ר\"ש", "ארישא", "קאי", "האבר", "והבשר", "המדולדלין", "בבהמה", "מטמא", "טומאת", "אוכלין", "במקומן", "וצריכין", "הכשר", "ורבי", "שמעון", "מטהר"]
def paragraph17 : List String := ["אמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "מ\"ט", "דר\"ש", "אמר", "קרא", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל", "אוכל", "שאי", "אתה", "יכול", "להאכילו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev isFood (canFeedOthers hanging : Bool) := canFeedOthers && !hanging
abbrev rabbisImpure (hanging prepared : Bool) := hanging && prepared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 39).take 3 = ["אסי", "אמר", "רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 7 = ["אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל"]) ∧
    (isFood c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 6 = ["מטמא", "טומאת", "אוכלין", "במקומן", "וצריכין", "הכשר"]) ∧
    (rabbisImpure true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HangingLimbIsNotFood
