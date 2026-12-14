import VerifiedTalmud.Catalog
/-! 91a:12–13. The first flag marks a vessel that rested in those open areas when Shabbat began, the second one that rested in the house. Rabbi Shimon treats them as one domain only for vessels that rested in them. Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. The first flag marks an eiruv, the second an article worn out of the house. Rav Sheshet raised the objection and answered it himself: a hat or a scarf worn out of the house. -/
namespace Talmud.VesselsThatRestedInTheCourtyard
open Catalog

def paragraph12 : List String := ["מתיב", "רב", "ששת", "ר\"ש", "אומר", "אחד", "גגות", "אחד", "חצירות", "ואחד", "קרפיפות", "רשות", "אחת", "הן", "לכלים", "ששבתו", "בתוכן", "ולא", "לכלים", "ששבתו", "בתוך", "הבית", "אי", "אמרת", "בשלמא", "דעירבו", "היינו", "דמשכחת", "לה", "מאני", "דבתים", "בחצר"]
def paragraph13 : List String := ["אלא", "אי", "אמרת", "בשלא", "עירבו", "היכי", "משכחת", "לה", "מאני", "דבתים", "בחצר", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בכומתא", "וסודרא"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayMove (restedInOpen restedInHouse : Bool) := restedInOpen && !restedInHouse
abbrev houseVesselOutside (eruv worn : Bool) := eruv || worn

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (o h : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["ולא", "לכלים", "ששבתו", "בתוך", "הבית"]) ∧
    (mayMove true false = true ∧ mayMove o true = false ∧ mayMove false h = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 2 = ["בכומתא", "וסודרא"]) ∧
    (houseVesselOutside false true = true ∧ houseVesselOutside true w = true ∧ houseVesselOutside false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.VesselsThatRestedInTheCourtyard
