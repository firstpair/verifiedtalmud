import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33a:16–18. Rabbi Yitzḥak of Migdal limits it to married men. The first flag marks a married man, the second a wife who counts wrongly. The first flag marks starting a count from every emission, the second restarting when red blood comes within the count. Cuthean women see red blood and fold it into a count begun from green blood, so the count is wrong. Rabbi Meir’s remark that counting from every blood would be a great remedy is not modeled as a named statement. -/
namespace Talmud.CutheansAsMarriedMen
open Catalog

def paragraph16 : List String := ["מפני", "שהן", "בועלי", "נדות", "וכו'", "אטו", "כולהו", "בועלי", "נדות", "נינהו", "א\"ר", "יצחק", "מגדלאה", "בנשואות", "שנו"]
def paragraph17 : List String := ["והן", "יושבות", "על", "דם", "וכו'", "תניא", "אר\"מ", "אם", "הן", "יושבות", "על", "כל", "דם", "ודם", "תקנה", "גדולה", "היא", "להן"]
def paragraph18 : List String := ["אלא", "שרואות", "דם", "אדום", "ומשלימות", "אותו", "לדם", "ירוק"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev bedImpure (married consortsWithNiddah : Bool) := married && consortsWithNiddah
abbrev countsCorrectly (fromEveryBlood restartsOnRed : Bool) := fromEveryBlood && restartsOnRed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-migdal» then decide ((words.drop 11).take 3 = ["יצחק", "מגדלאה", "בנשואות"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     (words.drop 13).take 2 = ["בנשואות", "שנו"]) ∧
    (bedImpure false c = false ∧ bedImpure true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e r : Bool) :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     (words.drop 37).take 4 = ["ומשלימות", "אותו", "לדם", "ירוק"]) ∧
    (countsCorrectly true false = false ∧ (countsCorrectly e r = true ↔ (e = true ∧ r = true))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.CutheansAsMarriedMen
