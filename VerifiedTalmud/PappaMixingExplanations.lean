import VerifiedTalmud.Catalog
/-! 60a:8. Compare only the two stated explanations for mixing outside the usual season. Treat the possibility of tasting as an independent condition. An absent waiver or lack of knowledge suffices for failure of the first test. This does not deny the separate tasting argument. -/
namespace Talmud.PappaMixingExplanations
open Catalog

def words : List String := ["והאידנא", "דקא", "מערבי", "שלא", "בין", "הגיתות", "אמר", "רב", "פפא", "דידעי", "וקא", "מחלי", "רב", "אחא", "בריה", "דרב", "איקא", "אמר", "הא", "מני", "רבי", "אחא", "היא", "דתניא", "רבי", "אחא", "מתיר", "בדבר", "הנטעם:"]

abbrev consent (knows waives : Bool) := knows = true ∧ waives = true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 1 = ["פפא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 13).take 1 = ["אחא"]) else
  false

theorem textualCase (k w taste : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 6).take 6 = ["אמר", "רב", "פפא", "דידעי", "וקא", "מחלי"] ∧
     (words.drop 24).take 5 = ["רבי", "אחא", "מתיר", "בדבר", "הנטעם:"]) ∧
    ((consent k w ∧ taste = false) ↔ (k = true ∧ w = true ∧ taste = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> cases taste <;> decide

theorem consequence (k w taste : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 9).take 3 = ["דידעי", "וקא", "מחלי"] ∧
     (words.drop 26).take 3 = ["מתיר", "בדבר", "הנטעם:"]) ∧
    ((taste = true ∧ ¬ consent k w) ↔ taste = true ∧ (k = false ∨ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> cases taste <;> decide

end Talmud.PappaMixingExplanations
