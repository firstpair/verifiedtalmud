import VerifiedTalmud.Catalog
/-! 85b:1. Let t be the weight needed to set the Sabbath aside. The Temple service meets it, and saving a life outweighs the service. Circumcision concerns one limb of 248. The speaker is written Rabbi Elazar and is taken as Rabbi Elazar ben Azarya, who is named with his companions at the start of the discussion. -/
namespace Talmud.OneLimbOfTwoHundredFortyEight
open Catalog

def words : List String := ["אבל", "להחיות", "אפילו", "מעל", "מזבחי", "ומה", "זה", "שספק", "יש", "ממש", "בדבריו", "ספק", "אין", "ממש", "בדבריו", "ועבודה", "דוחה", "שבת", "קל", "וחומר", "לפקוח", "נפש", "שדוחה", "את", "השבת", "נענה", "רבי", "אלעזר", "ואמר", "ומה", "מילה", "שהיא", "אחד", "ממאתים", "וארבעים", "ושמונה", "איברים", "שבאדם", "דוחה", "את", "השבת", "קל", "וחומר", "לכל", "גופו", "שדוחה", "את", "השבת"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 26).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (service life t : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 15).take 7 = ["ועבודה", "דוחה", "שבת", "קל", "וחומר", "לפקוח", "נפש"]) ∧
    (service ≥ t → life ≥ service → life ≥ t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (one whole t : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 29).take 8 = ["ומה", "מילה", "שהיא", "אחד", "ממאתים", "וארבעים", "ושמונה", "איברים"]) ∧
    (one = 1 → whole = 248 → one ≥ t → whole ≥ t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneLimbOfTwoHundredFortyEight
