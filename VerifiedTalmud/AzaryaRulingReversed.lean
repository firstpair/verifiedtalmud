import VerifiedTalmud.Catalog
/-! 56a:2–3. A true flag marks the view that states a fixed rule. The other view reaches its result through estimated intent. Code the two rulings about Rabbi Elazar ben Azarya as true and false. The speaker, written Rav Ḥanina, is not modeled. -/
namespace Talmud.AzaryaRulingReversed
open Catalog

def paragraph2 : List String := ["מאן", "דאמר", "הלכה", "שפיר", "מאן", "דאמר", "אין", "הלכה", "הכא", "נמי", "אומדן", "דעתא", "הוא", "משום", "איקרובי", "דעתא", "הוא", "והא", "איקרבא", "ליה", "דעתא"]
def paragraph3 : List String := ["יתיב", "רב", "חנינא", "קמיה", "דרבי", "ינאי", "וקאמר", "הלכה", "כרבי", "אלעזר", "בן", "עזריה", "אמר", "ליה", "פוק", "קרי", "קראך", "לברא", "אין", "הלכה", "כרבי", "אלעזר", "בן", "עזריה"]

def words : List String := paragraph2 ++ paragraph3
abbrev viaEstimate (statedRule : Bool) := !statedRule
abbrev agree (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 26).take 1 = ["ינאי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 30).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 0).take 4 = ["מאן", "דאמר", "הלכה", "שפיר"] ∧
     (words.drop 10).take 3 = ["אומדן", "דעתא", "הוא"]) ∧
    (viaEstimate h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 28).take 5 = ["הלכה", "כרבי", "אלעזר", "בן", "עזריה"] ∧
     (words.drop 39).take 6 = ["אין", "הלכה", "כרבי", "אלעזר", "בן", "עזריה"]) ∧
    (agree true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AzaryaRulingReversed
