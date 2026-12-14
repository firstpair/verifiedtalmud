import VerifiedTalmud.Catalog
/-! 21b:12–13. A true flag records a red interior. The comparison with Sumkhos is noted in the text. Only the interior color is modeled. -/
namespace Talmud.RedInsideTest
open Catalog

def paragraph12 : List String := ["ותניא", "אידך", "המפלת", "חתיכה", "ר'", "אחא", "אומר", "קורעה", "אם", "תוכה", "מאדים", "טמאה", "ואם", "לאו", "טהורה"]
def paragraph13 : List String := ["כסומכוס", "ועדיפא", "מסומכוס"]

def words : List String := paragraph12 ++ paragraph13
abbrev impure (redInside : Bool) := redInside

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 15).take 1 = ["כסומכוס"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 8).take 7 = ["אם", "תוכה", "מאדים", "טמאה", "ואם", "לאו", "טהורה"]) ∧
    (impure r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 15).take 3 = ["כסומכוס", "ועדיפא", "מסומכוס"]) ∧
    (impure a ≠ impure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RedInsideTest
