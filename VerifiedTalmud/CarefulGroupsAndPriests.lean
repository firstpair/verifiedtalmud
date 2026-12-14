import VerifiedTalmud.Catalog
/-! 103a:20–22. The first flag marks priests and the second Rav Yosef’s answer, that members of a Paschal group are careful. Abaye grants this only to priests. Preparations of a commandment override Shabbat, yet the act is altered wherever alteration is possible. -/
namespace Talmud.CarefulGroupsAndPriests
open Catalog

def paragraph20 : List String := ["אישתיק", "כי", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "הכי", "אמר", "לי", "רב", "ספרא", "אמר", "ליה", "מאי", "טעמא", "לא", "תשני", "ליה", "בני", "חבורה", "זריזין", "הן"]
def paragraph21 : List String := ["ואביי", "כהנים", "זריזין", "הן", "אמרינן", "בני", "חבורה", "זריזין", "הן", "לא", "אמרינן"]
def paragraph22 : List String := ["רבא", "אמר", "רבי", "אליעזר", "היא", "דאמר", "מכשירי", "מצוה", "דוחין", "את", "השבת", "ומודה", "ר'", "אליעזר", "דכמה", "דאפשר", "לשנויי", "משנינן"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev noDecree (priests yosefView : Bool) := priests || yosefView
abbrev usualWay (changePossible : Bool) := !changePossible

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  if p = «rav-safra» then decide ((words.drop 11).take 1 = ["ספרא"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["ואביי"]) else
  if p = «rava» then decide ((words.drop 34).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 36).take 3 = ["רבי", "אליעזר", "היא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 10 = ["כהנים", "זריזין", "הן", "אמרינן", "בני", "חבורה", "זריזין", "הן", "לא", "אמרינן"]) ∧
    (noDecree false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 48).take 4 = ["דכמה", "דאפשר", "לשנויי", "משנינן"]) ∧
    (usualWay p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CarefulGroupsAndPriests
