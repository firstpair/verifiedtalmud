import VerifiedTalmud.Catalog
/-! 93b:4–5. Assume proceeds are an integral multiple of total investment. Each partner’s share uses the same multiplier. With investments one and three and proceeds eight, the proposed proportional division differs from equal division. The Gemara asks why the Tosefta omitted that distinction. -/
namespace Talmud.TheUnstatedDivisionOfOxProfits
open Catalog

def paragraph4 : List String := ["אבל", "שור", "לחרישה", "ועומד", "לטביחה", "מאי", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו", "אדתני", "סיפא", "לקח", "זה", "בשלו", "וזה", "בשלו", "ונתערבו", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"]
def paragraph5 : List String := ["ליפלוג", "וליתני", "בדידיה", "במד\"א", "בשור", "לחרישה", "ועומד", "לחרישה", "אבל", "בשור", "לחרישה", "ועומד", "לטביחה", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"]

def words : List String := paragraph4 ++ paragraph5
abbrev proportional297 (a b scale : Nat) := (a * scale,b * scale)

theorem textualCase (a b k : Nat) :
    ((words.drop 16).take 14 = ["לקח", "זה", "בשלו", "וזה", "בשלו", "ונתערבו", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"]) ∧
    ((proportional297 a b k).1 + (proportional297 a b k).2 = (a+b)*k) := by
  refine ⟨by decide, ?_⟩
  exact (Nat.add_mul a b k).symm

theorem consequence  :
    ((words.drop 30).take 3 = ["ליפלוג", "וליתני", "בדידיה"] ∧
     (words.drop 38).take 13 = ["אבל", "בשור", "לחרישה", "ועומד", "לטביחה", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"]) ∧
    (proportional297 1 3 2 = (2,6) ∧ proportional297 1 3 2 ≠ (4,4)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnstatedDivisionOfOxProfits
