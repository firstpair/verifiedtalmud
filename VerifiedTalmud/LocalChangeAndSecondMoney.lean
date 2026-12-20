import VerifiedTalmud.Catalog
/-! 45a:5, 45a:9–10, 45a:11. For this proposed inference hold gold’s legal status open. A separate allowance for locally circulating copper can explain the example even if gold is excluded. In this version of Rabbi Yoḥanan and Reish Lakish’s discussion, permit second money provisionally. The choice of gold still tests whether Beit Hillel classify it as currency relative to silver. Rava’s response appeals to special permission to spend the funds there. Model the local allowance as independent of a general permission for second money. -/
namespace Talmud.LocalChangeAndSecondMoney
open Catalog

def paragraph5 : List String := ["ת\"ש", "הפורט", "סלע", "ממעות", "מעשר", "שני", "ב\"ש", "אומרים", "בכל", "הסלע", "מעות", "וב\"ה", "אומרים", "בשקל", "כסף", "בשקל", "מעות", "השתא", "לב\"ש", "לגבי", "פריטי", "מחללינן", "לגבי", "דהבא", "מיבעיא", "שאני", "פריטי", "באתרא", "דסגיין", "חריפי"]
def paragraph9 : List String := ["ולמ\"ד", "סלעין", "על", "דינרין", "מחלוקת", "אדמיפלגי", "בסלעין", "על", "דינרין", "לפלגי", "בסלעין", "על", "סלעין"]
def paragraph10 : List String := ["אי", "אפלגי", "בסלעין", "על", "סלעין", "הוה", "אמינא", "ה\"מ", "בסלעין", "על", "סלעין", "אבל", "בסלעין", "על", "דינרין", "מודו", "להו", "ב\"ה", "לב\"ש", "דדהבא", "לגבי", "כספא", "פירא", "הוי", "ולא", "מחללינן", "קמ\"ל"]
def paragraph11 : List String := ["ת\"ש", "הפורט", "סלע", "של", "מעשר", "שני", "בירושלים", "ב\"ש", "אומרים", "בכל", "הסלע", "מעות", "וב\"ה", "אומרים", "בשקל", "כסף", "בשקל", "מעות", "השתא", "כספא", "לגבי", "פריטי", "מחללינן", "ולא", "אמרינן", "כסף", "ראשון", "ולא", "כסף", "שני", "לגבי", "דהבא", "דחשיב", "מיניה", "מי", "אמרינן", "כסף", "ראשון", "ולא", "כסף", "שני"]
def context45ap6 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "רבי", "יוחנן", "וריש", "לקיש", "חד", "אמר", "מחלוקת", "בסלעין", "על", "דינרים", "דב\"ש", "סברי", "הכסף", "כסף", "ראשון", "ולא", "כסף", "שני"]
def context45ap12 : List String := ["אמר", "רבא", "ירושלים", "קמותבת", "שאני", "ירושלים", "דכתיב", "ביה", "(דברים", "יד,", "כו)", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "בבקר", "ובצאן"]
def context45ap7 : List String := ["וב\"ה", "סברי", "הכסף", "כסף", "ריבה", "ואפילו", "כסף", "שני", "אבל", "פירות", "על", "דינרין", "דברי", "הכל", "מחללינן", "דאכתי", "כסף", "ראשון", "הוא"]
def words : List String := paragraph5 ++ paragraph9 ++ paragraph10 ++ paragraph11

def accepted (gold localCopper : Bool) := gold || localCopper
def allowed (secondMoney treatsGoldAsCoin toGold : Bool) :=
  secondMoney && (!toGold || treatsGoldAsCoin)
def withinCity (jerusalem general : Bool) := jerusalem || general

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context45ap6.drop 4).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context45ap6.drop 6).take 2 = ["וריש", "לקיש"]) else
  if p = «rava» then decide ((context45ap12.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem copper (gold localCopper : Bool) :
    ((words.drop 17).take 8 = ["השתא", "לב\"ש", "לגבי", "פריטי", "מחללינן", "לגבי", "דהבא", "מיבעיא"] ∧
     (words.drop 25).take 5 = ["שאני", "פריטי", "באתרא", "דסגיין", "חריפי"]) ∧
    ((accepted gold localCopper = true ∧ gold = false) ↔ localCopper = true ∧ gold = false) := by
  refine ⟨by decide, ?_⟩
  cases gold <;> cases localCopper <;> decide

theorem sameCoin (gold : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context45ap6.drop 17).take 5 = ["כסף", "ראשון", "ולא", "כסף", "שני"] ∧
     (context45ap7.drop 5).take 3 = ["ואפילו", "כסף", "שני"] ∧
     (words.drop 39).take 4 = ["לפלגי", "בסלעין", "על", "סלעין"] ∧
     (words.drop 58).take 9 = ["מודו", "להו", "ב\"ה", "לב\"ש", "דדהבא", "לגבי", "כספא", "פירא", "הוי"]) ∧
    ((allowed true gold false ≠ allowed true gold true ↔ gold = false) ∧ allowed false gold true = false) := by
  refine ⟨by decide, ?_⟩
  cases gold <;> decide

theorem locality (general : Bool) :
    (inPassage «rava» = true ∧
     (context45ap6.drop 17).take 5 = ["כסף", "ראשון", "ולא", "כסף", "שני"] ∧
     (words.drop 71).take 6 = ["הפורט", "סלע", "של", "מעשר", "שני", "בירושלים"] ∧
     (words.drop 93).take 7 = ["ולא", "אמרינן", "כסף", "ראשון", "ולא", "כסף", "שני"]) ∧
    (withinCity true general = true ∧ (withinCity true general ≠ withinCity false general ↔ general = false)) := by
  refine ⟨by decide, ?_⟩
  cases general <;> decide

end Talmud.LocalChangeAndSecondMoney
