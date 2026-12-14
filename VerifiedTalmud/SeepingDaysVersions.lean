import VerifiedTalmud.Catalog
/-! 75a:2–3. Read the pair as two and three in the same unit. Each version raises the lower figure by one. Take the lower figure of each pair. -/
namespace Talmud.SeepingDaysVersions
open Catalog

def paragraph2 : List String := ["איתמר", "בי", "רב", "משמיה", "דרב", "אמרי", "תרתי", "תלת", "ושמואל", "אמר", "תלת", "ד'"]
def paragraph3 : List String := ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "בי", "רב", "אמרי", "משמיה", "דרב", "תלת", "ד'", "ושמואל", "אמר", "ד'", "ה'"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["משמיה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 2 = ["תרתי", "תלת"]) ∧
    (a = 2 → b = 3 → b = a + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (suraRav suraShmuel pumRav : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 5 = ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו"]) ∧
    (suraShmuel = suraRav + 1 → pumRav = suraRav + 1 → pumRav = suraShmuel) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeepingDaysVersions
