import VerifiedTalmud.Catalog
/-! 48b:18–19. Label the two families by Booleans. A possible assignment of the surviving child to the claimant supplies the response in the one-priest challenge. Fix the surviving family and compare opposite claimants. This isolates the logical issue before Shmuel’s answer. -/
namespace Talmud.TheTwoPossibleRedemptionClaimants
open Catalog

def paragraph18 : List String := ["גמ׳", "מ\"ש", "שני", "כהנים", "דאזיל", "לגבי", "האי", "ומדחי", "ליה", "ואזיל", "לגבי", "האי", "ומדחי", "ליה"]
def paragraph19 : List String := ["כהן", "אחד", "נמי", "ליזיל", "לגבי", "האי", "ולידחייה", "וליזיל", "לגבי", "האי", "ולידחייה", "אמר", "שמואל"]

def words : List String := paragraph18 ++ paragraph19
abbrev canDeflect (claimant survivor : Bool) := claimant == survivor

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 8 = ["מ\"ש", "שני", "כהנים", "דאזיל", "לגבי", "האי", "ומדחי", "ליה"] ∧
     (words.drop 14).take 7 = ["כהן", "אחד", "נמי", "ליזיל", "לגבי", "האי", "ולידחייה"]) ∧
    (∃ s : Bool, canDeflect c s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 6 = ["וליזיל", "לגבי", "האי", "ולידחייה", "אמר", "שמואל"]) ∧
    (¬ (canDeflect true s = true ∧ canDeflect false s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheTwoPossibleRedemptionClaimants
