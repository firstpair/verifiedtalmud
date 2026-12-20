import VerifiedTalmud.Catalog
/-! 42b:14. Keep the Babylonian gloss of bran water for dyeing leather separate from the following use of an immature grain loaf over a pot. Either ingredient witnesses grain in the list. Restrict the comparison to the leavened products under discussion. Model the mishna’s warning and karet as distinct coordinates, with the full bread case excluded for this product. -/
namespace Talmud.BranWaterInTheDyeHouse
open Catalog

def words : List String := ["וזומן", "של", "צבעים", "וכו':", "הכא", "תרגימו", "מיא", "דחיורי", "דצבעי", "בהו", "לבא:"]
def context42ap17 : List String := ["זה", "הכלל", "כל", "שהוא", "ממין", "דגן", "הרי", "זה", "עובר", "בפסח", "הרי", "אלו", "באזהרה", "ואין", "בהן", "משום", "כרת:"]
def context42bp15 : List String := ["ועמילן", "של", "טבחים", "וכו':", "פת", "תבואה", "שלא", "הביאה", "שליש", "שמניחה", "על", "פי", "קדירה", "ושואבת", "הזוהמא:"]


def dyersBroth (bran leather : Bool) := bran && leather
def grainSource (bran immatureLoaf : Bool) := bran || immatureLoaf
def penalty (listed fullBread : Bool) := (listed || fullBread, fullBread)

theorem grainWitness (b l i : Bool) :
    ((context42ap17.drop 2).take 4 = ["כל", "שהוא", "ממין", "דגן"] ∧
     (context42bp15.drop 4).take 5 = ["פת", "תבואה", "שלא", "הביאה", "שליש"] ∧
     (words.drop 6).take 5 = ["מיא", "דחיורי", "דצבעי", "בהו", "לבא:"]) ∧
    ((dyersBroth b l = true ∧ grainSource b i ≠ i) ↔ b = true ∧ l = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> cases i <;> decide

theorem listedProduct (b l : Bool) :
    ((context42ap17.drop 10).take 7 = ["הרי", "אלו", "באזהרה", "ואין", "בהן", "משום", "כרת:"] ∧
     (words.drop 0).take 3 = ["וזומן", "של", "צבעים"]) ∧
    (penalty (dyersBroth b l) false = (true,false) ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.BranWaterInTheDyeHouse
