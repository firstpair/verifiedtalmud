import VerifiedTalmud.Catalog
/-! 141b:7–9. The flags record whether the fetus disqualifies the household from teruma and whether it entitles them to eat it. Rabbi Yosei is taken as ben Ḥalafta. The first flag marks a recipient fit to inherit; the second marks a gift as opposed to an inheritance. -/
namespace Talmud.FetusAcquiresOrNot
open Catalog

def paragraph7 : List String := ["ולימא", "ליה", "רבי", "יוסי", "היא", "דאמר", "עובר", "קני", "דתנן", "עובר", "פוסל", "ואינו", "מאכיל", "דברי", "רבי", "יוסי"]
def paragraph8 : List String := ["שאני", "ירושה", "הבאה", "מאיליה"]
def paragraph9 : List String := ["ולימא", "ליה", "רבי", "יוחנן", "בן", "ברוקה", "היא", "דאמר", "לא", "שנא", "ירושה", "ולא", "שנא", "מתנה", "דתנן", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "אם", "אמר", "על", "מי", "שראוי", "ליורשו", "דבריו", "קיימין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev yose (disqualifies feeds : Bool) := disqualifies && !feeds
abbrev wordsStand (fitToInherit asGift : Bool) := fitToInherit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 22).take 4 = ["רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 9).take 7 = ["עובר", "פוסל", "ואינו", "מאכיל", "דברי", "רבי", "יוסי"]) ∧
    (yose d f = true ↔ d = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 28).take 6 = ["לא", "שנא", "ירושה", "ולא", "שנא", "מתנה"]) ∧
    (wordsStand true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FetusAcquiresOrNot
