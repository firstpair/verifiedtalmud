import VerifiedTalmud.Catalog
/-! 55b:5–7. Only if it is clear, not clouded, and also not fetid; the flags mark clear and fetid fluid. It is kosher only if it can live by being force-fed; otherwise it is a tereifa. Rabbi Zeira is assigned to the catalog’s merged rav-zera entry. -/
namespace Talmud.KidneyFluidAndLowerJaw
open Catalog

def paragraph5 : List String := ["ומים", "זכין", "כשרים", "לא", "אמרן", "אלא", "דצילי", "אבל", "עכירי", "טרפה", "וכי", "צילי", "נמי", "לא", "אמרן", "אלא", "דלא", "סריח", "אבל", "סריח", "טרפה"]
def paragraph6 : List String := ["הכוליא", "שהקטינה", "בדקה", "עד", "כפול", "בגסה", "עד", "כענבה", "בינונית:"]
def paragraph7 : List String := ["(ניטל", "לחי", "התחתון:", "א\"ר", "זירא", "לא", "שנו", "אלא", "שיכולה", "לחיות", "על", "ידי", "לעיטה", "והמראה", "טרפה):"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev kosherFluid (clear fetid : Bool) : Bool := clear && !fetid
abbrev kosherJaw (jawRemoved canBeFed : Bool) : Bool := !jawRemoved || canBeFed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 34).take 1 = ["זירא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 11 = ["אבל", "עכירי", "טרפה", "וכי", "צילי", "נמי", "לא", "אמרן", "אלא", "דלא", "סריח"]) ∧
    (kosherFluid false f = false ∧ kosherFluid true true = false ∧ kosherFluid true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 35).take 8 = ["לא", "שנו", "אלא", "שיכולה", "לחיות", "על", "ידי", "לעיטה"]) ∧
    (kosherJaw true false = false ∧ kosherJaw true true = true ∧ kosherJaw false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KidneyFluidAndLowerJaw
