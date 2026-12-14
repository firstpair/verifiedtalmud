import VerifiedTalmud.Catalog
/-! 15b:2. Represent Rabbi Yose’s understanding and Rabbi Meir’s stated source separately. The authorities are distinct people. Under Rav Nahman’s explanation, a reply targeting Hanina addresses only the perceived source. -/
namespace Talmud.MeirMisunderstoodSource
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "ר\"מ", "מדברי", "רבי", "יהושע", "קאמר", "אמאי", "מהדר", "ליה", "ר'", "יוסי", "מדר'", "חנינא", "סגן", "הכהנים", "א\"ל", "רב", "נחמן", "רבי", "יוסי", "לאו", "אדעתיה", "דהוא", "סבר", "ר\"מ", "מדרבי", "חנינא", "סגן", "הכהנים", "קא\"ל", "וא\"ל", "אנא", "מדר'", "יהושע", "קאמינ'"]

def attributedSource (asUnderstood : Bool) : Person := if asUnderstood then «rabbi-hanina-segan-hakohanim» else «rabbi-yehoshua-b-hananyah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 1 = ["יהושע"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 1 = ["נחמן"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 14).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 20).take 4 = ["רבי", "יוסי", "לאו", "אדעתיה"] ∧
     (words.drop 24).take 8 = ["דהוא", "סבר", "ר\"מ", "מדרבי", "חנינא", "סגן", "הכהנים", "קא\"ל"]) ∧
    (attributedSource true = «rabbi-hanina-segan-hakohanim» ∧ attributedSource true ≠ attributedSource false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (side : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 32).take 5 = ["וא\"ל", "אנא", "מדר'", "יהושע", "קאמינ'"]) ∧
    (attributedSource side = «rabbi-yehoshua-b-hananyah» ↔ side = false) := by
  refine ⟨by decide, ?_⟩
  cases side <;> decide

end Talmud.MeirMisunderstoodSource
