import VerifiedTalmud.Catalog
/-! 112a:1. Assume the first placement inside leaves only residual blood. Rabbi Nehemiah is identified in 112a:2 as holding that the residual act also incurs liability. Keep every other requirement for liability fixed and recover the premise supplied by Nehemiah’s view. -/
namespace Talmud.OrderAndResidualBlood
open Catalog

def words : List String := ["גמ׳", "בשלמא", "בחוץ", "וחזר", "ונתן", "בפנים", "שכולו", "ראוי", "להיות", "בפנים", "אבל", "בפנים", "והעלן", "בחוץ", "שיריים", "נינהו"]

def context112ap2 : List String := ["הא", "מני", "רבי", "נחמיה", "היא", "דאמר", "שירי", "הדם", "שהקריבן", "בחוץ", "חייב"]
abbrev outside1886 (insideFirst residualLiability : Bool) := !insideFirst || residualLiability
def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context112ap2.drop 2).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 6).take 4 = ["שכולו", "ראוי", "להיות", "בפנים"] ∧
     (words.drop 14).take 2 = ["שיריים", "נינהו"]) ∧
    (outside1886 false r ≠ outside1886 true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 2).take 4 = ["בחוץ", "וחזר", "ונתן", "בפנים"] ∧
     (words.drop 11).take 3 = ["בפנים", "והעלן", "בחוץ"]) ∧
    ((outside1886 false r = true ∧ outside1886 true r = true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OrderAndResidualBlood
