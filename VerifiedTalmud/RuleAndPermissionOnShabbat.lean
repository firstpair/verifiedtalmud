import VerifiedTalmud.Catalog
/-! 12b:3. Rabbi Neḥemya’s reported permission in a particular case is compatible with Rabbi Ḥanina’s general permission but cannot logically force a universal rule by itself. In a case falling under the stated rule, the only counterexample to the direction from general permission to its instance would combine the rule with denial in that instance. -/
namespace Talmud.RuleAndPermissionOnShabbat
open Catalog

def words : List String := ["מסייע", "ליה", "לרבי", "חנינא", "דאמר", "רבי", "חנינא", "הבולע", "נימא", "של", "מים", "מותר", "להחם", "לו", "חמין", "בשבת", "ומעשה", "באחד", "שבלע", "נימא", "של", "מים", "והתיר", "רבי", "נחמיה", "להחם", "לו", "חמין", "בשבת", "אדהכי", "והכי", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ליגמע", "חלא"]

def supports (rule instanceGranted : Bool) := rule = true → instanceGranted = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 23).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 4 = ["מסייע", "ליה", "לרבי", "חנינא"] ∧
     (words.drop 16).take 2 = ["ומעשה", "באחד"] ∧
     (words.drop 22).take 3 = ["והתיר", "רבי", "נחמיה"]) ∧
    (supports true true ∧ supports false true) := by
  refine ⟨by decide, ?_⟩
  simp [supports]

theorem consequence (r p : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 4).take 3 = ["דאמר", "רבי", "חנינא"] ∧
     (words.drop 22).take 3 = ["והתיר", "רבי", "נחמיה"]) ∧
    (¬supports r p ↔ r = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> simp [supports]

end Talmud.RuleAndPermissionOnShabbat
