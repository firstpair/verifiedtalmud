import VerifiedTalmud.Catalog
/-! 44a:4–5. The first flag marks building a temporary tent anew, the second a Festival or Shabbat. Rav Naḥman bar Yitzḥak (written ר״נ בר יצחק) raises this baraita against Rava. The first flag marks a person standing as a wall, the second a bed and sheet spread to keep the sun off the dead or the food. The second baraita permits both. -/
namespace Talmud.HumanWallOnAFestival
open Catalog

def paragraph4 : List String := ["איתיביה", "ר\"נ", "בר", "יצחק", "לרבא", "נפל", "דופנה", "לא", "יעמיד", "בה", "אדם", "בהמה", "וכלים", "ולא", "יזקוף", "את", "המטה", "לפרוס", "עליה", "סדין", "לפי", "שאין", "עושין", "אהל", "עראי", "בתחילה", "ביו\"ט", "ואין", "צריך", "לומר", "בשבת"]
def paragraph5 : List String := ["א\"ל", "את", "אמרת", "לי", "מהא", "ואנא", "אמינא", "לך", "מהא", "עושה", "אדם", "את", "חבירו", "דופן", "כדי", "שיאכל", "וישתה", "וישן", "ויזקוף", "את", "המטה", "ויפרוס", "עליה", "סדין", "כדי", "שלא", "תפול", "חמה", "על", "המת", "ועל", "האוכלין"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayErect (newTemporary holyDay : Bool) : Bool := !(newTemporary && holyDay)
abbrev allowedPartition (human forShade : Bool) : Bool := human || forShade

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["שאין", "עושין", "אהל", "עראי", "בתחילה"]) ∧
    (mayErect t true = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["עושה", "אדם", "את", "חבירו", "דופן"]) ∧
    (allowedPartition h f = false ↔ (h = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.HumanWallOnAFestival
