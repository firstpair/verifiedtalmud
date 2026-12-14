import VerifiedTalmud.Catalog
/-! 138b:5–7. Two about Shabbat and one about Torah. Rav permits the wineskin only with two people and not with one. Abaye adds that a canopy is forbidden even with ten. -/
namespace Talmud.TwoOnShabbatOneOnTorah
open Catalog

def paragraph5 : List String := ["שלח", "ליה", "רמי", "בר", "יחזקאל", "לרב", "הונא", "אימא", "לן", "איזי", "הנך", "מילי", "מעלייתא", "דאמרת", "לן", "משמיה", "דרב", "תרתי", "בשבת", "וחדא", "בתורה"]
def paragraph6 : List String := ["שלח", "ליה", "הא", "דתניא", "גוד", "בכיסנא", "מותר", "לנטותה", "בשבת", "אמר", "רב", "לא", "שנו", "אלא", "בב'", "בני", "אדם", "אבל", "באדם", "אחד", "אסור"]
def paragraph7 : List String := ["אמר", "אביי", "וכילה", "אפילו", "בי'", "בני", "אדם", "אסור", "אי", "אפשר", "דלא", "מימתחא", "פורתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev statements (onShabbat onTorah : Nat) := onShabbat + onTorah
abbrev maySpread (canopy : Bool) (people : Nat) : Bool := !canopy && decide (2 ≤ people)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 2).take 5 = ["רמי", "בר", "יחזקאל", "לרב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 4 = ["לרב", "הונא", "אימא", "לן"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["משמיה", "דרב", "תרתי"]) else
  if p = «abaye» then decide ((words.drop 42).take 3 = ["אמר", "אביי", "וכילה"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["תרתי", "בשבת", "וחדא", "בתורה"]) ∧
    (statements 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["אבל", "באדם", "אחד", "אסור"] ∧
     (words.drop 47).take 5 = ["בני", "אדם", "אסור", "אי", "אפשר"]) ∧
    (maySpread false 2 = true ∧ maySpread false 1 = false ∧ maySpread true 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOnShabbatOneOnTorah
