import VerifiedTalmud.Catalog
/-! 4b:1–3. Measure the gap in whole handbreadths. Let u be the positive number per cubit. The platform has an existing wall and the hollow needs to create one. Hold the other requirements fixed and vary only the distance from the hollow. -/
namespace Talmud.JoiningOrCreatingAWall
open Catalog

def paragraph1 : List String := ["פחות", "משלשה", "טפחים", "כשרה"]
def paragraph2 : List String := ["מאי", "שנא", "התם", "דאמרת", "פחות", "מארבע", "אמות", "ומאי", "שנא", "הכא", "דאמרת", "פחות", "משלשה", "טפחים"]
def paragraph3 : List String := ["התם", "דאיתיה", "לדופן", "פחות", "מארבע", "אמות", "סגיא", "הכא", "לשוויי", "לדופן", "פחות", "משלשה", "טפחים", "אין", "אי", "לא", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev platform1921 (gap unit : Nat) := gap < 4 * unit
abbrev hollow1921 (gap : Nat) := gap < 3

theorem textualCase (g u : Nat) :
    ((words.drop 18).take 7 = ["התם", "דאיתיה", "לדופן", "פחות", "מארבע", "אמות", "סגיא"] ∧
     (words.drop 25).take 6 = ["הכא", "לשוויי", "לדופן", "פחות", "משלשה", "טפחים"]) ∧
    (0 < u → (¬ (platform1921 g u ↔ hollow1921 g) ↔ 3 ≤ g ∧ g < 4*u)) := by
  refine ⟨by decide, ?_⟩
  unfold platform1921 hollow1921
  omega

theorem consequence (g : Nat) :
    ((words.drop 0).take 4 = ["פחות", "משלשה", "טפחים", "כשרה"] ∧
     (words.drop 31).take 4 = ["אין", "אי", "לא", "לא"]) ∧
    (hollow1921 g ∧ ¬ hollow1921 (g+1) ↔ g = 2) := by
  refine ⟨by decide, ?_⟩
  unfold hollow1921
  omega

end Talmud.JoiningOrCreatingAWall
