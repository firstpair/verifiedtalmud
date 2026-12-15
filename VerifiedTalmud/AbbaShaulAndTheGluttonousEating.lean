import VerifiedTalmud.Catalog
/-! 40a:5–6. He says the baraita follows Abba Shaul, so the Gemara must find the two ways of eating that the baraita contrasts. Reish Lakish says one who eats gluttonously on Yom Kippur is exempt, so such eating does not violate the affliction; ordinary eating does. -/
namespace Talmud.AbbaShaulAndTheGluttonousEating
open Catalog

def paragraph5 : List String := ["אלא", "לרב", "יצחק", "בר", "אבדימי", "דאמר", "אבא", "שאול", "היא", "הכא", "מאי", "תרי", "גווני", "איכא"]
def paragraph6 : List String := ["וכי", "תימא", "רצה", "לתאבון", "אוכלה", "רצה", "אכילה", "גסה", "אוכלה", "אכילה", "גסה", "מי", "שמה", "אכילה", "והאמר", "ר\"ל", "האוכל", "אכילה", "גסה", "ביוה\"כ", "פטור", "מלא", "תעונה"]

def words : List String := paragraph5 ++ paragraph6
abbrev twoWays (abbaShaul : Bool) (ways : Nat) : Bool := abbaShaul && decide (ways = 2)
abbrev affliction (ate gluttonous : Bool) : Bool := ate && !gluttonous

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 4).take 1 = ["אבדימי"]) else
  if p = «abba-shaul» then decide ((words.drop 7).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 0).take 9 = ["אלא", "לרב", "יצחק", "בר", "אבדימי", "דאמר", "אבא", "שאול", "היא"]) ∧
    (twoWays true 2 = true ∧ twoWays false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 30).take 3 = ["האוכל", "אכילה", "גסה"]) ∧
    (affliction true true = false ∧ affliction true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulAndTheGluttonousEating
