import VerifiedTalmud.Catalog
/-! 75a:12–13. Seasons are numbered 0 Nisan, 1 Tammuz, 2 Tishrei, 3 Tevet. Rabbi Shmuel bar Yitzḥak reconciles the rulings: in the Nisan and Tishrei seasons day and night are equal; in Tammuz and Tevet they are not. Material 0 is hair, 1 wool, 2 linen. Hair is rinsed, wool dried, linen left to age. The Hebrew reads רבי יהודה and the English Rav Yehuda, so he is left unnamed. -/
namespace Talmud.SeasonsOfEqualDayAndNight
open Catalog

def paragraph12 : List String := ["א\"ר", "שמואל", "בר", "יצחק", "ולא", "פליגי", "הא", "בתקופת", "ניסן", "ותשרי", "הא", "בתקופת", "תמוז", "וטבת"]
def paragraph13 : List String := ["אמר", "רבי", "יהודה", "הני", "רווקי", "דארמאי", "דמזיא", "מדיחן", "דעמרא", "מנגבן", "דכיתנא", "מישנן", "ואי", "איכא", "קטרי", "שרי", "להו", "הני", "דקולי", "וחלאתא", "דארמאי", "דחיטי", "בחבלי", "דצורי", "מדיחן"]

def words : List String := paragraph12 ++ paragraph13
abbrev equalSeason (season : Nat) : Bool := season == 0 || season == 2
abbrev treatment (material : Nat) : String := if material = 0 then "rinse" else if material = 1 then "dry" else "leave"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 6).take 8 = ["הא", "בתקופת", "ניסן", "ותשרי", "הא", "בתקופת", "תמוז", "וטבת"]) ∧
    (((List.range 4).filter equalSeason).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 20).take 6 = ["דמזיא", "מדיחן", "דעמרא", "מנגבן", "דכיתנא", "מישנן"]) ∧
    (treatment 0 = "rinse" ∧ treatment 1 = "dry" ∧ treatment 2 = "leave") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeasonsOfEqualDayAndNight
