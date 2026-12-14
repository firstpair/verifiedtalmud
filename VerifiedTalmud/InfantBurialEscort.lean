import VerifiedTalmud.Catalog
/-! 24a:17–18. Count the two names in the chain. Rav Giddel bar Menashya has no catalog entry of his own and is not modeled as a person. Let m and w count men and women among three escorts, restricted to the two compositions the text compares. -/
namespace Talmud.InfantBurialEscort
open Catalog

def paragraph17 : List String := ["ר\"א", "אומר", "משחרב", "בית", "המקדש", "עצרת", "כשבת", "וכו':", "אמר", "רב", "גידל", "בר", "מנשיא", "אמר", "שמואל", "הלכה", "כר\"ג"]
def paragraph18 : List String := ["ואיכא", "דמתני", "להא", "דרב", "גידל", "בר", "מנשיא", "אהא", "כל", "ל'", "יום", "תינוק", "יוצא", "בחיק", "ונקבר", "באשה", "אחת", "ושני", "אנשים", "אבל", "לא", "באיש", "אחד", "ושתי", "נשים"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 7 = ["אמר", "רב", "גידל", "בר", "מנשיא", "אמר", "שמואל"]) ∧
    (n = 2 → n - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m w : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 10 = ["באשה", "אחת", "ושני", "אנשים", "אבל", "לא", "באיש", "אחד", "ושתי", "נשים"]) ∧
    (m + w = 3 → (m = 2 ∧ w = 1 ∨ m = 1 ∧ w = 2) → (2 ≤ m ↔ w = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InfantBurialEscort
