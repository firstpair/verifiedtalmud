import VerifiedTalmud.Catalog
/-! 22b:9–10. Model elapsed whole days against the thirty-day threshold. Reciprocal hosting discharges an existing obligation and is allowed immediately. A delay of k days suffices precisely when it covers the unelapsed part of thirty days. -/
namespace Talmud.ReciprocalGatheringDelay
open Catalog

def paragraph9 : List String := ["אמימר", "מתני", "הכי", "אמר", "רבה", "בר", "בר", "חנה", "ולשמחת", "מריעות", "מותר", "ליכנס", "לאלתר", "והא", "תניא", "לשמחה", "שלשים", "ולמריעות", "שלשים"]
def paragraph10 : List String := ["ל\"ק", "הא", "באריסותא", "הא", "בפורענותא"]

def words : List String := paragraph9 ++ paragraph10
def admitted (returning : Bool) (elapsed : Nat) := returning = true ∨ 30 ≤ elapsed

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 1 = ["רבה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 8).take 5 = ["ולשמחת", "מריעות", "מותר", "ליכנס", "לאלתר"] ∧
     (words.drop 17).take 2 = ["ולמריעות", "שלשים"]) ∧
    ((admitted true d ∧ ¬ admitted false d) ↔ d < 30) := by
  refine ⟨by decide, ?_⟩
  simp [admitted]

theorem consequence (d k : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 20).take 4 = ["הא", "באריסותא", "הא", "בפורענותא"]) ∧
    (admitted false (d+k) ↔ 30-d ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [admitted] <;> omega

end Talmud.ReciprocalGatheringDelay
