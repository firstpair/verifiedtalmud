import VerifiedTalmud.Catalog
/-! 27b:7–9. The number counts the oaths taken about the same loaf. However many there are, eating it makes him liable only once. The first flag marks a vain oath, the second intentional transgression. The result is coded 1 for lashes, 2 for a sliding-scale offering, 0 for exemption. Both oaths bring lashes when intentional; unwittingly, the oath on an utterance brings an offering and the vain oath nothing. -/
namespace Talmud.ThreeOathsOneLoaf
open Catalog

def paragraph7 : List String := ["מתני׳", "שבועה", "שלא", "אוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה", "שבועה", "שלא", "אוכלנה", "ואכלה", "אינו", "חייב", "אלא", "אחת"]
def paragraph8 : List String := ["זו", "היא", "שבועת", "בטוי", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"]
def paragraph9 : List String := ["שבועת", "שוא", "חייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev penalty (vain intentional : Bool) : Nat := if intentional then 1 else if vain then 0 else 2
abbrev liabilities (oaths : Nat) : Nat := if oaths = 0 then 0 else 1

theorem textualCase (n : Nat) :
    ((words.drop 9).take 8 = ["שבועה", "שלא", "אוכלנה", "ואכלה", "אינו", "חייב", "אלא", "אחת"]) ∧
    (liabilities (n + 1) = 1) := by
  refine ⟨by decide, ?_⟩
  simp [liabilities]

theorem consequence (v : Bool) :
    ((words.drop 30).take 9 = ["שבועת", "שוא", "חייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור:"]) ∧
    (penalty v true = 1 ∧ penalty false false = 2 ∧ penalty true false = 0) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ThreeOathsOneLoaf
