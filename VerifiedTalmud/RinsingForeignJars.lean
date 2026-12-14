import VerifiedTalmud.Catalog
/-! 33b:7–8. The first flag marks a vessel into which wine is put for long keeping. The second marks heavy absorption. Both rulings give slight absorption as the reason that rinsing is enough. -/
namespace Talmud.RinsingForeignJars
open Catalog

def paragraph7 : List String := ["דבי", "פרזק", "רופילא", "אנס", "הני", "כובי", "מפומבדיתא", "רמא", "בהו", "חמרא", "אהדרינהו", "ניהלייהו", "אתו", "שיילוהו", "לרב", "יהודה", "אמר", "דבר", "שאין", "מכניסו", "לקיום", "הוא", "משכשכן", "במים", "והן", "מותרין"]
def paragraph8 : List String := ["אמר", "רב", "עוירא", "הני", "חצבי", "שחימי", "דארמאי", "כיון", "דלא", "בלעי", "טובא", "משכשכן", "במים", "ומותרין", "אמר", "רב", "פפי", "הני", "פתוותא", "דבי", "מיכסי", "כיון", "דלא", "בלעי", "טובא", "משכשכן", "במים", "ומותרין"]

def words : List String := paragraph7 ++ paragraph8
abbrev rinseSuffices (storage absorbs : Bool) := !storage && !absorbs

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["לרב", "יהודה"]) else
  if p = «rav-avira» then decide ((words.drop 28).take 1 = ["עוירא"]) else
  if p = «rav-pappi» then decide ((words.drop 42).take 1 = ["פפי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-avira» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 17).take 9 = ["דבר", "שאין", "מכניסו", "לקיום", "הוא", "משכשכן", "במים", "והן", "מותרין"]) ∧
    (rinseSuffices s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-avira» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 33).take 7 = ["כיון", "דלא", "בלעי", "טובא", "משכשכן", "במים", "ומותרין"]) ∧
    (rinseSuffices false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RinsingForeignJars
