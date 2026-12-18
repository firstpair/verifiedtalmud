import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62b:7–9. Rabba limits it to fodder that has grown stalks; Rav Yosef extends it to soft growth. Plain Rabba is taken as Rabba bar Naḥmani. The tanna has two bearers and is not linked. With the wife pregnant the words stand: for Rabba only when the pregnancy is recognizable, for Rav Yosef even when it is not. -/
namespace Talmud.FodderOrSoftGrowth
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "לא", "א\"ר", "אליעזר", "בן", "יעקב", "אלא", "בשחת", "אבל", "באגם", "לא", "רב", "יוסף", "אמר", "אפילו", "באגם", "מאי", "משמע", "דהאי", "אגם", "לישנא", "דבוצלנא", "הוא", "אר\"א", "דאמר", "קרא", "(ישעיהו", "נח,", "ה)", "הלכוף", "כאגמון", "ראשו"]
def paragraph8 : List String := ["כמאן", "אזלא", "הא", "דתניא", "האומר", "לחברו", "אם", "ילדה", "אשתך", "נקבה", "מקודשת", "לי", "לא", "אמר", "כלום", "וא\"ר", "חנינא", "לא", "שנו", "אלא", "שאין", "אשתו", "מעוברת", "אבל", "אשתו", "מעוברת", "דבריו", "קיימין", "כמאן", "אי", "כרבה", "כשהוכר", "עוברה", "אי", "כרב", "יוסף", "אע\"פ", "שלא", "הוכר", "עוברה"]
def paragraph9 : List String := ["ואיכא", "דאמרי", "אמר", "רבה", "לא", "א\"ר", "אליעזר", "בן", "יעקב", "אלא", "בשחת", "דבי", "כיבשא", "אבל", "בשחת", "דבי", "שקיא", "לא", "רב", "יוסף", "אמר", "אפילו", "בשחת", "דבי", "שקיא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev valid (followsYosef grownToStalk : Bool) := followsYosef || grownToStalk
abbrev betrothalHolds (followsYosef fetusRecognized : Bool) := followsYosef || fetusRecognized

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "לא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 5 = ["רב", "יוסף", "אמר", "אפילו", "באגם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-teruma-detached» then decide ((paragraph7.drop 2).take 5 = ["לא", "א\"ר", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph7.drop 24).take 1 = ["אר\"א"]) else
  if p = «rabbi-chanina-b-chama» then decide ((paragraph8.drop 15).take 2 = ["וא\"ר", "חנינא"]) else
  false

theorem textualCase (g : Bool) :
    (participant «eliezer-ben-yaakov-teruma-detached» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 10 = ["אלא", "בשחת", "אבל", "באגם", "לא", "רב", "יוסף", "אמר", "אפילו", "באגם"]) ∧
    ((valid false g = true ↔ g = true) ∧ valid true g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    (participant «eliezer-ben-yaakov-teruma-detached» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 62).take 4 = ["אי", "כרבה", "כשהוכר", "עוברה"]) ∧
    ((betrothalHolds false r = true ↔ r = true) ∧ betrothalHolds true r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FodderOrSoftGrowth
