import VerifiedTalmud.Catalog
/-! 59b:8–9. Treat the low barrier as removing the specified resident’s restriction on the others. Assume each resident considered would otherwise restrict use. Assume two independent restrictions of the stated kind and no other obstacles. Both cease exactly when each entrance has the separation described. -/
namespace Talmud.HisdaAlleyThreshold
open Catalog

def paragraph8 : List String := ["אמר", "מר", "או", "כולה", "או", "מבוי", "מבוי", "בפני", "עצמו", "מ\"ש", "דלחצאין", "דלא", "דאסרי", "אהדדי", "מבוי", "מבוי", "נמי", "אסרי", "אהדדי"]
def paragraph9 : List String := ["הב\"ע", "כגון", "דעבוד", "דקה", "וכי", "הא", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "אחד", "מבני", "מבוי", "שעשה", "דקה", "לפתחו", "אינו", "אוסר", "על", "בני", "מבוי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev stillRestricts (resident barrier : Bool) := resident && !barrier

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 32).take 1 = ["חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 26).take 7 = ["רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא"] ∧
     (words.drop 36).take 8 = ["שעשה", "דקה", "לפתחו", "אינו", "אוסר", "על", "בני", "מבוי:"]) ∧
    (stillRestricts true b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["מבוי", "מבוי", "נמי", "אסרי", "אהדדי"] ∧
     (words.drop 20).take 3 = ["כגון", "דעבוד", "דקה"]) ∧
    ((stillRestricts true a || stillRestricts true b) = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HisdaAlleyThreshold
