import VerifiedTalmud.Catalog
/-! 78b:1–3. Use flavor and strict majority as tests for the same component. Exclude ties. Record in order whether wine or blood is treated as water. The subsequent wording objection remains open. -/
namespace Talmud.FlavorMajorityAndTheWaterComparison
open Catalog

def paragraph1 : List String := ["אלא", "מין", "בשאינו", "מינו", "בטעמא", "מין", "במינו", "ברובא"]
def paragraph2 : List String := ["ונשער", "מין", "במינו", "כמין", "בשאינו", "מינו", "דתנן", "נתערב", "ביין", "רואין", "אותו", "כאילו", "הוא", "מים", "מאי", "לאו", "רואין", "אותו", "ליין", "כאילו", "הוא", "מים"]
def paragraph3 : List String := ["לא", "רואין", "אותו", "לדם", "כאילו", "הוא", "מים", "אי", "הכי", "בטל", "מיבעי", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev controls (same flavor majority : Bool) := if same then majority else flavor
abbrev diluted (wineAsWater : Bool) := (wineAsWater, !wineAsWater)

theorem textualCase (f m : Bool) :
    ((words.drop 1).take 7 = ["מין", "בשאינו", "מינו", "בטעמא", "מין", "במינו", "ברובא"]) ∧
    ((controls true f m ≠ controls false f m) ↔ f ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence  :
    ((words.drop 22).take 8 = ["מאי", "לאו", "רואין", "אותו", "ליין", "כאילו", "הוא", "מים"] ∧
     (words.drop 30).take 7 = ["לא", "רואין", "אותו", "לדם", "כאילו", "הוא", "מים"]) ∧
    (diluted true = (true,false) ∧ diluted false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlavorMajorityAndTheWaterComparison
