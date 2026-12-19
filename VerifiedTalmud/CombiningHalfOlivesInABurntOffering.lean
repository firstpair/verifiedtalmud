import VerifiedTalmud.Catalog
/-! 79a:6. Count half-olives in Rabbi Yehoshua’s comparison. A burnt offering has one altar destination for both components. In these units exactly one of each creates a difference. Rav Pappa identifies the offering of the libations. Even its full survival contributes nothing toward the required animal material. -/
namespace Talmud.CombiningHalfOlivesInABurntOffering
open Catalog

def words : List String := ["ובעולה", "אפילו", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם", "מפני", "שכולה", "כליל", "ובמנחה", "אע\"פ", "שכולה", "קיימת", "לא", "יזרוק"]

def context79ap5 : List String := ["רבי", "יהושע", "היא", "דתניא", "רבי", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "מהן", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אין", "זורק", "את", "הדם"]
def context79ap7 : List String := ["מנחה", "מאי", "עבידתה", "אמר", "רב", "פפא", "מנחת", "נסכים", "סלקא", "דעתך", "אמינא", "כיון", "דקא", "אתיא", "מכח", "זבח", "כגופיה", "דזבח", "דמי", "קמ\"ל"]
def remains (burnt : Bool) (meat fat _meal : Nat) :=
  if burnt then 2 ≤ meat + fat else 2 ≤ meat ∨ 2 ≤ fat
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context79ap5.drop 4).take 3 = ["רבי", "יהושע", "אומר"]) else
  if p = «rav-pappa» then decide ((context79ap7.drop 3).take 5 = ["אמר", "רב", "פפא", "מנחת", "נסכים"]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 11 = ["ובעולה", "אפילו", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם"] ∧
     (words.drop 11).take 3 = ["מפני", "שכולה", "כליל"]) ∧
    (((context79ap5.drop 12).take 8 = ["כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם"] ∧ (context79ap5.drop 20).take 10 = ["כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אין", "זורק", "את", "הדם"]) ∧ ((remains true m f 0 ∧ ¬ remains false m f 0) ↔ m = 1 ∧ f = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [remains]
  <;> omega

theorem consequence (b : Bool) (m f flour : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["ובמנחה", "אע\"פ", "שכולה", "קיימת", "לא", "יזרוק"]) ∧
    ((remains b m f flour ↔ remains b m f 0) ∧ ¬ remains b 0 0 flour) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [remains]

end Talmud.CombiningHalfOlivesInABurntOffering
