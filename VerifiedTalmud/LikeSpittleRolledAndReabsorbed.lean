import VerifiedTalmud.Catalog
/-! 56a:3–5. The first flag marks a fluid that gathers and comes out, the second one that is drawn back in. Blood does not gather and come out, so it is excluded whatever else is true of it. Rabbi Yoḥanan in the name of Rabbi Shimon bar Yoḥai revises the comparison: like spittle, the fluid must gather, come out and be drawn back in. Milk gathers and comes out but is not drawn back, so it is excluded. -/
namespace Talmud.LikeSpittleRolledAndReabsorbed
open Catalog

def paragraph3 : List String := ["ואיפוך", "אנא", "אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "דומיא", "דרוק", "מה", "רוק", "שמתעגל", "ויוצא", "אף", "כל", "שמתעגל", "ויוצא", "יצא", "דם", "שאין", "מתעגל", "ויוצא"]
def paragraph4 : List String := ["והרי", "חלב", "שבאשה", "שמתעגל", "ויוצא", "ואמר", "מר", "חלב", "שבאשה", "מטמא", "טומאת", "משקין", "טומאת", "משקין", "אין", "אבל", "לא", "טומאה", "חמורה"]
def paragraph5 : List String := ["אלא", "אמר", "ר'", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "דומיא", "דרוק", "מה", "רוק", "מתעגל", "ויוצא", "וחוזר", "ונבלע", "אף", "כל", "מתעגל", "ויוצא", "וחוזר", "ונבלע", "יצא", "דם", "שאינו", "מתעגל", "ויוצא", "יצא", "חלב", "שבאשה", "שאע\"פ", "שמתעגל", "ויוצא", "אינו", "חוזר", "ונבלע"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev severeFluid (rolls reabsorbed : Bool) := rolls && reabsorbed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["מה", "רוק", "שמתעגל", "ויוצא", "אף", "כל", "שמתעגל", "ויוצא"]) ∧
    (severeFluid false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 72).take 3 = ["יצא", "חלב", "שבאשה"]) ∧
    (severeFluid true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LikeSpittleRolledAndReabsorbed
