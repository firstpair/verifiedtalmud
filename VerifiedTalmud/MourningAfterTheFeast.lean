import VerifiedTalmud.Catalog
/-! 4b:9–10. Stage 1 is when the body leaves the house; stage 2 when the grave is closed. Seven days of feast, then seven of mourning. -/
namespace Talmud.MourningAfterTheFeast
open Catalog

def paragraph9 : List String := ["מאי", "קולא", "אילימא", "דקתני", "בועל", "בעילת", "מצוה", "ופורש", "התם", "משום", "דלא", "חל", "עליו", "אבילותא", "אי", "לרבי", "אליעזר", "עד", "שיצא", "מפתח", "הבית", "אי", "לרבי", "יהושע", "עד", "שיסתם", "הגולל"]
def paragraph10 : List String := ["אלא", "דקתני", "נוהג", "שבעת", "ימי", "המשתה", "ואח\"כ", "נוהג", "שבעת", "ימי", "אבילות"]

def words : List String := paragraph9 ++ paragraph10
abbrev mourningBegins (sage : Person) : Nat := if sage = «rabbi-eliezer-b-hyrcanus» then 1 else if sage = «rabbi-yehoshua-b-hananyah» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 13 = ["אי", "לרבי", "אליעזר", "עד", "שיצא", "מפתח", "הבית", "אי", "לרבי", "יהושע", "עד", "שיסתם", "הגולל"]) ∧
    (mourningBegins «rabbi-eliezer-b-hyrcanus» = 1 ∧ mourningBegins «rabbi-yehoshua-b-hananyah» = 2 ∧ mourningBegins «rabbi-eliezer-b-hyrcanus» < mourningBegins «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f m : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 4 = ["נוהג", "שבעת", "ימי", "המשתה"] ∧
     (words.drop 34).take 4 = ["נוהג", "שבעת", "ימי", "אבילות"]) ∧
    (f = 7 → m = 7 → f + m = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MourningAfterTheFeast
