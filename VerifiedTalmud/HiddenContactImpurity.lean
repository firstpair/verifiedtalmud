import VerifiedTalmud.Catalog
/-! 129a:1–2. The question assumes that contact in a concealed place does not impart impurity. He assigns the baraita to Rabbi Meir, for whom concealed contact also imparts impurity. -/
namespace Talmud.HiddenContactImpurity
open Catalog

def paragraph1 : List String := ["טומאת", "בית", "הסתרים", "היא", "וטומאת", "בית", "הסתרים", "לא", "מטמא"]
def paragraph2 : List String := ["אמר", "ליה", "אף", "לדידי", "קשיא", "לי", "ושאילתיה", "לרבי", "אבא", "בר", "ממל", "ואמר", "לי", "הא", "מני", "רבי", "מאיר", "היא", "דאמר", "טומאת", "בית", "הסתרים", "מטמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev imparts (hiddenContact likeMeir : Bool) := !hiddenContact || likeMeir

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 17).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 5 = ["וטומאת", "בית", "הסתרים", "לא", "מטמא"]) ∧
    (imparts h false = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 10 = ["הא", "מני", "רבי", "מאיר", "היא", "דאמר", "טומאת", "בית", "הסתרים", "מטמא"]) ∧
    (imparts h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HiddenContactImpurity
