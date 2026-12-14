import VerifiedTalmud.Catalog
/-! 58b:10–11. Number the four corners from zero around the altar and take the next corner in the direction of travel. Count four steps around the same four corners. The direction of the circuit is the point in dispute and is not fixed here. -/
namespace Talmud.AltarCircuitDirection
open Catalog

def paragraph10 : List String := ["דכולי", "עלמא", "מיהא", "בההוא", "קרן", "דפגע", "ברישא", "לא", "עביד", "מאי", "טעמא", "אמר", "שמואל", "דאמר", "קרא", "ויצא", "אל", "המזבח", "עד", "דנפיק", "מכוליה", "מזבח"]
def paragraph11 : List String := ["ולרבי", "עקיבא", "נקיף", "דרך", "ימין", "לימא", "בדרמי", "בר", "יחזקאל", "קא", "מיפלגי"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 23).take 1 = ["עקיבא"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 28).take 3 = ["בדרמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 3).take 6 = ["בההוא", "קרן", "דפגע", "ברישא", "לא", "עביד"]) ∧
    (k < 4 → (k + 1) % 4 ≠ k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 24).take 3 = ["נקיף", "דרך", "ימין"]) ∧
    (k < 4 → (k + 4) % 4 = k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AltarCircuitDirection
