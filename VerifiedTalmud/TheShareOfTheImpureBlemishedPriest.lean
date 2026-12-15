import VerifiedTalmud.Catalog
/-! 99a:8–9. Compare unconditional inclusion with the alternative that requires present fitness to eat. The mourning High Priest can serve but cannot eat now. Apply the same necessary condition to the impure blemished priest. -/
namespace Talmud.TheShareOfTheImpureBlemishedPriest
open Catalog

def paragraph8 : List String := ["בעי", "ר\"ל", "בעל", "מום", "והוא", "טמא", "מהו", "שיחלקו", "לו", "כיון", "דלא", "חזי", "ורחמנא", "רבייה", "לא", "שנא", "מה", "לי", "טמא", "מה", "לי", "בעל", "מום", "או", "דלמא", "ראוי", "לאכילה", "חולק", "שאינו", "ראוי", "לאכילה", "אינו", "חולק"]
def paragraph9 : List String := ["אמר", "רבה", "ת\"ש", "כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "לאכול", "לערב", "ש\"מ", "ראוי", "לאכילה", "בעינן", "ש\"מ"]

def words : List String := paragraph8 ++ paragraph9
abbrev share (canServe included canEat : Bool) := (canServe || included) && canEat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 34).take 1 = ["רבה"]) else
  false

theorem textualCase (eats : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 6 = ["בעי", "ר\"ל", "בעל", "מום", "והוא", "טמא"] ∧
     (words.drop 25).take 8 = ["ראוי", "לאכילה", "חולק", "שאינו", "ראוי", "לאכילה", "אינו", "חולק"]) ∧
    (share false true eats ≠ true ↔ eats = false) := by
  refine ⟨by decide, ?_⟩
  cases eats <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 33).take 2 = ["אמר", "רבה"] ∧
     (words.drop 36).take 10 = ["כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "לאכול", "לערב"] ∧
     (words.drop 47).take 3 = ["ראוי", "לאכילה", "בעינן"]) ∧
    (share true false false = false ∧ share false true false = false ∧ share false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheShareOfTheImpureBlemishedPriest
