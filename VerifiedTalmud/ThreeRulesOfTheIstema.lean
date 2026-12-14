import VerifiedTalmud.Catalog
/-! 57b:16–17. Rabbi Abbahu gave one word. It was not understood, so Abaye gave another in the name of Rav. It is not subject to diverse kinds, it does not become impure with leprous marks, and one may not go out with it. -/
namespace Talmud.ThreeRulesOfTheIstema
open Catalog

def paragraph16 : List String := ["מאי", "איסטמא", "א\"ר", "אבהו", "ביזיוני", "מאי", "ביזיוני", "אמר", "אביי", "אמר", "רב", "כליא", "פרוחי"]
def paragraph17 : List String := ["ת\"ר", "ג'", "דברים", "נאמרו", "באיסטמא", "אין", "בה", "משום", "כלאים", "ואינה", "מטמאה", "בנגעים", "ואין", "יוצאין", "בה", "לרה\"ר"]

def words : List String := paragraph16 ++ paragraph17
abbrev glosses (firstUnderstood : Bool) (offered : Nat) : Nat := if firstUnderstood then offered else offered + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["אבהו", "ביזיוני"]) else
  if p = «abaye» then decide ((words.drop 7).take 4 = ["אמר", "אביי", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 8).take 4 = ["אביי", "אמר", "רב", "כליא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 2 = ["מאי", "ביזיוני"]) ∧
    (glosses true 1 = 1 ∧ glosses false 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 10 = ["אין", "בה", "משום", "כלאים", "ואינה", "מטמאה", "בנגעים", "ואין", "יוצאין", "בה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeRulesOfTheIstema
