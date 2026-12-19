import VerifiedTalmud.Catalog
/-! 12b:3–5. Model the stated explanation for acquiring separate parcels together. A self-moving entity can be classified with land without sharing the earth’s physical continuity. The next clause can include sacred property without liability for misuse. Rabbi Yoḥanan identifies lesser offerings under Rabbi Yosei HaGelili’s ownership view at 12b:6. Hold the other conditions of damages fixed. -/
namespace Talmud.MovingPropertyAndLesserSanctity
open Catalog

def paragraph3 : List String := ["ה\"נ", "שאני", "מקרקעי", "דניידי", "ממקרקעי", "דלא", "ניידי", "עבדא", "מקרקעי", "דניידי", "הוא", "התם", "סדנא", "דארעא", "חד", "הוא:"]
def paragraph4 : List String := ["נכסים", "שאין", "בהן", "מעילה", "וכו':"]
def paragraph5 : List String := ["מעילה", "הוא", "דלית", "בהו", "הא", "מקדש", "קדשי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context12bp6 : List String := ["מאן", "תנא", "א\"ר", "יוחנן", "בקדשים", "קלים", "ואליבא", "דר'", "יוסי", "הגלילי", "דאמר", "ממון", "בעלים", "הוא"]
def connected (likeLand moves : Bool) := likeLand && !moves
def excluded (sacred misuse broad : Bool) := misuse || (sacred && broad)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context12bp6.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yose-hagelili» then decide ((context12bp6.drop 7).take 3 = ["דר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (mobile : Bool) :
    ((words.drop 1).take 6 = ["שאני", "מקרקעי", "דניידי", "ממקרקעי", "דלא", "ניידי"] ∧
     (words.drop 12).take 4 = ["סדנא", "דארעא", "חד", "הוא:"]) ∧
    (connected true mobile ≠ connected true false ↔ mobile = true) := by
  refine ⟨by decide, ?_⟩
  cases mobile <;> decide

theorem consequence (sacred misuse : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 16).take 4 = ["נכסים", "שאין", "בהן", "מעילה"] ∧
     (words.drop 21).take 7 = ["מעילה", "הוא", "דלית", "בהו", "הא", "מקדש", "קדשי"]) ∧
    (((context12bp6.drop 4).take 2 = ["בקדשים", "קלים"] ∧ (context12bp6.drop 11).take 3 = ["ממון", "בעלים", "הוא"]) ∧ (excluded sacred misuse true ≠ excluded sacred misuse false ↔ sacred = true ∧ misuse = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sacred <;> cases misuse <;> decide

end Talmud.MovingPropertyAndLesserSanctity
