import VerifiedTalmud.Catalog
/-! 5a:7–9. For integral handbreadths, a point strictly above ten and one strictly below ten differ by at least two. This leaves the exact boundary unclassified. At the minimum gap in whole handbreadths, both initial positions can be recovered from the strict thresholds. -/
namespace Talmud.YoseAndTheBasketAboveTen
open Catalog

def paragraph7 : List String := ["לימא", "דלא", "כרבי", "יוסי", "בר'", "יהודה", "דתניא", "רבי", "יוסי", "בר'", "יהודה", "אומר", "נעץ", "קנה", "בר\"ה", "ובראשו", "טרסקל", "זרק", "ונח", "על", "גביו", "חייב"]
def paragraph8 : List String := ["דאי", "כר'", "יוסי", "בר'", "יהודה", "פשט", "בעל", "הבית", "את", "ידו", "לחוץ", "ונתן", "לתוך", "ידו", "של", "עני", "אמאי", "חייב", "מרה\"י", "לרה\"י", "קא", "מפיק"]
def paragraph9 : List String := ["אפילו", "תימא", "רבי", "יוסי", "בר'", "יהודה", "התם", "למעלה", "מי'", "הכא", "למטה", "מי'"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev high (h : Nat) := 10 < h
abbrev low (h : Nat) := h < 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 3).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (h l : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 2 = ["נעץ", "קנה"] ∧
     (words.drop 51).take 2 = ["למעלה", "מי'"] ∧
     (words.drop 53).take 3 = ["הכא", "למטה", "מי'"]) ∧
    (high h → low l → l+2 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold high low
  omega

theorem consequence (h l : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 38).take 2 = ["אמאי", "חייב"] ∧
     (words.drop 44).take 4 = ["אפילו", "תימא", "רבי", "יוסי"] ∧
     (words.drop 50).take 3 = ["התם", "למעלה", "מי'"]) ∧
    (high h → low l → (h = l+2 ↔ l = 9 ∧ h = 11)) := by
  refine ⟨by decide, ?_⟩
  unfold high low
  omega

end Talmud.YoseAndTheBasketAboveTen
