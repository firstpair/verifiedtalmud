import VerifiedTalmud.Catalog
/-! 94a:2–4. For one sea use any common measuring unit in which q represents a quarter-kav. The grain limit for dirt is strict. Lentils admit the boundary. The reply distinguishes uprooted lentils from harvested grain. The two proposed tests agree at every amount except the boundary itself. -/
namespace Talmud.TheQuarterKavForLentilsAndGrain
open Catalog

def paragraph2 : List String := ["קטנית", "רובע", "עפרורית", "פחות", "מרובע"]
def paragraph3 : List String := ["ועפרורית", "רובע", "לא", "והא", "תניא", "המוכר", "פירות", "לחברו", "חטין", "מקבל", "עליו", "רובע", "קטנית", "לסאה", "שעורים", "מקבל", "עליו", "רובע", "נישובת", "לסאה", "עדשים", "מקבל", "עליו", "רובע", "עפרורית", "לסאה"]
def paragraph4 : List String := ["מאי", "לאו", "הוא", "הדין", "לחטים", "ולשעורין", "שאני", "עדשים", "דמיעקר", "עקרי", "להו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev accepts128 (lentils : Bool) (dirt quarter : Nat) := dirt < quarter ∨ (lentils = true ∧ dirt = quarter)

theorem textualCase (q : Nat) :
    ((words.drop 0).take 5 = ["קטנית", "רובע", "עפרורית", "פחות", "מרובע"] ∧
     (words.drop 25).take 6 = ["עדשים", "מקבל", "עליו", "רובע", "עפרורית", "לסאה"]) ∧
    (accepts128 true q q ∧ ¬ accepts128 false q q) := by
  refine ⟨by decide, ?_⟩
  simp [accepts128]

theorem consequence (d q : Nat) :
    ((words.drop 37).take 5 = ["שאני", "עדשים", "דמיעקר", "עקרי", "להו"]) ∧
    (d ≠ q → (accepts128 true d q ↔ accepts128 false d q)) := by
  refine ⟨by decide, ?_⟩
  unfold accepts128
  omega

end Talmud.TheQuarterKavForLentilsAndGrain
