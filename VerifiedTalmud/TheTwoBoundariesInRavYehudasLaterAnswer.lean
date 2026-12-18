import VerifiedTalmud.Catalog
/-! 76a:6–7. Ulla questions Rav Yehuda at 76a:5. Use ordered positions from the lower joint upwards. Compare the initial and later upper thresholds for the severance clause alone. No classification of the intervening region beyond this clause is inferred. In Rav Yehuda’s retrospective answer after Ulla left, removal is a distinct ground even where the severance threshold is not met. -/
namespace Talmud.TheTwoBoundariesInRavYehudasLaterAnswer
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רכובה", "בלא", "צומת", "הגידים", "וצומת", "הגידים", "בלא", "רכובה", "והא", "נחתכו", "קתני", "אישתיק"]
def paragraph7 : List String := ["לבתר", "דנפק", "אמר", "מ\"ט", "לא", "אמרי", "ליה", "למטה", "למטה", "מן", "הארכובה", "למעלה", "למעלה", "מצומת", "הגידין"]

def words : List String := paragraph6 ++ paragraph7
abbrev joint1564 (joint cut : Nat) := joint < cut
abbrev revised1564 (bundle cut : Nat) (removed : Bool) := bundle < cut ∨ removed
def inPassage (p : Person) : Bool := [«rav-yehudah-b-yechezkel»,«ulla»].contains p

theorem textualCase (j b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 2).take 8 = ["רכובה", "בלא", "צומת", "הגידים", "וצומת", "הגידים", "בלא", "רכובה"] ∧
     (words.drop 10).take 4 = ["והא", "נחתכו", "קתני", "אישתיק"] ∧
     (words.drop 25).take 4 = ["למעלה", "למעלה", "מצומת", "הגידין"]) ∧
    ((joint1564 j c ∧ ¬ revised1564 b c false) ↔ j < c ∧ c ≤ b) := by
  refine ⟨by decide, ?_⟩
  simp [joint1564, revised1564]

theorem consequence (b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 4 = ["וצומת", "הגידים", "בלא", "רכובה"] ∧
     (words.drop 14).take 7 = ["לבתר", "דנפק", "אמר", "מ\"ט", "לא", "אמרי", "ליה"] ∧
     (words.drop 25).take 4 = ["למעלה", "למעלה", "מצומת", "הגידין"]) ∧
    ((revised1564 b c true ∧ ¬ revised1564 b c false) ↔ c ≤ b) := by
  refine ⟨by decide, ?_⟩
  simp [revised1564]

end Talmud.TheTwoBoundariesInRavYehudasLaterAnswer
