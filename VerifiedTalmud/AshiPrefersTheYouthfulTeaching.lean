import VerifiedTalmud.Catalog
/-! 44b:1–4. The flags mark that silver is compared to gold and that Rabbi’s youthful teaching is followed. Silver is a commodity relative to gold on that teaching. The flags mark that copper circulates here and that it circulates everywhere. Since some places do not accept it, it is a commodity. -/
namespace Talmud.AshiPrefersTheYouthfulTeaching
open Catalog

def paragraph1 : List String := ["דחריף", "הוי", "טבעא", "דהבא", "דלא", "חריף", "הוי", "פירא", "וקני", "ליה", "פירא", "לטבעא"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "כילדותיה", "מסתברא", "מדקתני", "הנחשת", "קונה", "את", "הכסף"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "כספא", "לגבי", "דהבא", "פירא", "הוי", "היינו", "דקא", "תני", "הנחשת", "קונה", "את", "הכסף", "דאע\"פ", "דלגבי", "דהבא", "פירא", "הויא", "לגבי", "נחשת", "טבעא", "הוי", "אלא", "אי", "אמרת", "כספא", "לגבי", "דהבא", "טבעא", "הוי", "השתא", "לגבי", "דהבא", "דחשיב", "מיניה", "אמרת", "טבעא", "הוי", "לגבי", "נחשת", "דאיהו", "חשיב", "ואיהו", "חריף", "מבעיא"]
def paragraph4 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הני", "פריטי", "באתרא", "דסגיי", "אינהו", "חריפי", "טפי", "מכספא", "אימא", "טבעא", "הוי", "קמ\"ל", "כיון", "דאיכא", "דוכתא", "דלא", "סגי", "ביה", "פירא", "הוי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev silverCommodity (relativeToGold youthView : Bool) : Bool := relativeToGold && youthView
abbrev copperCurrency (circulatesHere circulatesEverywhere : Bool) : Bool := circulatesHere && circulatesEverywhere

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (g y : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 2 = ["כילדותיה", "מסתברא"]) ∧
    (silverCommodity g y = true → y = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases y <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 85).take 8 = ["כיון", "דאיכא", "דוכתא", "דלא", "סגי", "ביה", "פירא", "הוי"]) ∧
    (copperCurrency h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AshiPrefersTheYouthfulTeaching
