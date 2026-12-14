import VerifiedTalmud.Catalog
/-! 115a:8–9. One over the matza, one over the bitter herb, none over the two eaten together in memory of the Temple like Hillel. The flags record food that is dipped and a dip that is a liquid. Rav Pappa applies the rule to the lettuce. -/
namespace Talmud.MatzaAndBitterHerbTogether
open Catalog

def paragraph8 : List String := ["השתא", "דלא", "איתמר", "הלכתא", "לא", "כהלל", "ולא", "כרבנן", "מברך", "על", "אכילת", "מצה", "ואכיל", "והדר", "מברך", "על", "אכילת", "מרור", "ואכיל", "והדר", "אכיל", "מצה", "וחסא", "בהדי", "הדדי", "בלא", "ברכה", "זכר", "למקדש", "כהלל"]
def paragraph9 : List String := ["אמר", "רבי", "אלעזר", "אמר", "רב", "אושעיא", "כל", "שטיבולו", "במשקה", "צריך", "נטילת", "ידים", "אמר", "רב", "פפא", "שמע", "מינה", "האי", "חסא"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsWashing (dipped inLiquid : Bool) := dipped && inLiquid

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 5).take 2 = ["כהלל", "ולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 34).take 2 = ["רב", "אושעיא"]) else
  if p = «rav-pappa» then decide ((words.drop 43).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (overMatza overHerb overBoth : Nat) :
    (inPassage «hillel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 8 = ["והדר", "אכיל", "מצה", "וחסא", "בהדי", "הדדי", "בלא", "ברכה"]) ∧
    (overMatza = 1 → overHerb = 1 → overBoth = 0 → overMatza + overHerb + overBoth = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d l : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 36).take 6 = ["כל", "שטיבולו", "במשקה", "צריך", "נטילת", "ידים"]) ∧
    (needsWashing d l = true ↔ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.MatzaAndBitterHerbTogether
