import VerifiedTalmud.Catalog
/-! 31b:18–20. The first flag marks consecration for Temple maintenance, the second a by-product such as eggs or milk. For Temple maintenance one is liable even for the by-products. Without maintenance consecration, the item is an offering for the altar. Its by-products (milk, pigeon eggs) are not subject to misuse, though the offering itself is. Ravina, who speaks in 31b:18, is left unnamed because the catalog cannot tell which Ravina. -/
namespace Talmud.ChickenEggsOfTempleMaintenance
open Catalog

def paragraph18 : List String := ["הקדש", "בדק", "הבית", "חל", "על", "הכל", "לאיתויי", "מאי", "אמר", "רבינא", "לאיתויי", "שפויי", "וניבא"]
def paragraph19 : List String := ["ומועלין", "בגידוליהן", "לאתויי", "מאי", "אמר", "רב", "פפא", "לאתויי", "(בקדושת", "מזבח)", "חלב", "המוקדשין", "וביצי", "תורין"]
def paragraph20 : List String := ["כדתניא", "חלב", "המוקדשין", "וביצי", "תורין", "לא", "נהנין", "ולא", "מועלין", "בד\"א", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "הקדיש", "תרנגולת", "מועלין", "בביצתה", "חמורה", "מועלין", "בחלבה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev misuse (maintenance byProduct : Bool) : Bool := maintenance || !byProduct

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 17).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 43).take 4 = ["הקדיש", "תרנגולת", "מועלין", "בביצתה"]) ∧
    (misuse true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 28).take 8 = ["חלב", "המוקדשין", "וביצי", "תורין", "לא", "נהנין", "ולא", "מועלין"]) ∧
    (misuse false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ChickenEggsOfTempleMaintenance
