import VerifiedTalmud.Catalog
/-! 65b:16–18. Rabbi Zeira objects that a lamb grown into a ram changes its name. The first flag marks an animal already called by its adult name at birth, the second a physical change. Rava: a day-old ox is called an ox and a day-old ram a ram, so without a physical change the thief does not acquire. -/
namespace Talmud.DayOldOxIsCalledAnOx
open Catalog

def paragraph16 : List String := ["מתקיף", "לה", "רבי", "זירא", "וניקנינהו", "בשינוי", "השם"]
def paragraph17 : List String := ["אמר", "רבא", "שור", "בן", "יומו", "קרוי", "שור", "איל", "בן", "יומו", "קרוי", "איל", "שור", "בן", "יומו", "קרוי", "שור", "דכתיב", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "או", "עז", "כי", "יולד"]
def paragraph18 : List String := ["איל", "בן", "יומו", "קרוי", "איל", "דכתיב", "(בראשית", "לא,", "לח)", "ואילי", "צאנך", "לא", "אכלתי", "אילים", "הוא", "דלא", "אכל", "כבשים", "אכל", "אלא", "לאו", "ש\"מ", "איל", "בן", "יומו", "קרוי", "איל"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev thiefAcquires (sameNameAtBirth physicalChange : Bool) := !sameNameAtBirth || physicalChange

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רבי", "זירא"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["וניקנינהו", "בשינוי", "השם"]) ∧
    (thiefAcquires false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["שור", "בן", "יומו", "קרוי", "שור"]) ∧
    (thiefAcquires true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DayOldOxIsCalledAnOx
