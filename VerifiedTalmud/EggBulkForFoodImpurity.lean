import VerifiedTalmud.Catalog
/-! 80a:1–3. The flags mark food impurity and Yom Kippur. All measures are an olive-bulk except food impurity; on Yom Kippur the Sages set a large date. Food that comes from food is a hen’s egg, so food impurity is an egg-bulk. -/
namespace Talmud.EggBulkForFoodImpurity
open Catalog

def paragraph1 : List String := ["כל", "השיעורין", "כולן", "בכזית", "חוץ", "מטומאת", "אוכלין", "ששינה", "הכתוב", "במשמען", "ושינו", "חכמים", "בשיעורן", "וראיה", "לדבר", "יוה\"כ", "מאי", "שינה", "הכתוב", "במשמעו", "(ויקרא", "כג,", "כט)", "מלא", "תעונה", "ומאי", "שינו", "חכמים", "בשיעוריה", "ככותבת"]
def paragraph2 : List String := ["ומאי", "ראיה", "לדבר", "יוה\"כ", "דאי", "מהתם", "הוה", "אמינא", "אורחא", "דקרא", "הוא"]
def paragraph3 : List String := ["טומאת", "אוכלין", "כביצה", "מנלן", "א\"ר", "אבהו", "א\"ר", "אלעזר", "דאמר", "קרא", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "הבא", "מחמת", "אוכל", "ואיזה", "זה", "ביצת", "תרנגולת", "ואימא", "גדי", "מחוסר", "שחיטה", "ואימא", "בן", "פקועה", "טעון", "קריעה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev measureIs (foodImpurity yomKippur : Bool) : String := if foodImpurity then "egg" else if yomKippur then "date" else "olive"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 45).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 47).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["כל", "השיעורין", "כולן", "בכזית", "חוץ", "מטומאת", "אוכלין"]) ∧
    (measureIs false false = "olive" ∧ measureIs false true = "date" ∧ measureIs true y = "egg") := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 4 = ["ואיזה", "זה", "ביצת", "תרנגולת"]) ∧
    (measureIs true false = "egg") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggBulkForFoodImpurity
