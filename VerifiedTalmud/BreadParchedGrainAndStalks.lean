import VerifiedTalmud.Catalog
/-! 5a:3–4. One for bread, one for parched grain and one for fresh stalks; the verses are superfluous, so the general prohibition is split. The flags mark a derivation from bread and a feature unique to bread. Bread is singled out for ḥalla, so the derivation fails. -/
namespace Talmud.BreadParchedGrainAndStalks
open Catalog

def paragraph3 : List String := ["א\"ר", "יצחק", "האוכל", "לחם", "קלי", "וכרמל", "לוקה", "ג'", "והא", "אין", "לוקין", "על", "לאו", "שבכללות", "שאני", "הכא", "דמייתר", "קראי"]
def paragraph4 : List String := ["לימא", "קרא", "לחם", "ונילף", "קלי", "וכרמל", "מיניה", "איכא", "למיפרך", "מה", "ללחם", "שכן", "נתרבה", "אצל", "חלה"]

def words : List String := paragraph3 ++ paragraph4
abbrev lashes (bread parched stalks : Nat) : Nat := bread + parched + stalks
abbrev derivable (fromBread breadUnique : Bool) : Bool := fromBread && !breadUnique

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["יצחק", "האוכל"]) else
  false

theorem textualCase (b q c : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 5 = ["האוכל", "לחם", "קלי", "וכרמל", "לוקה"]) ∧
    (b = 1 → q = 1 → c = 1 → lashes b q c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold lashes
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 6 = ["מה", "ללחם", "שכן", "נתרבה", "אצל", "חלה"]) ∧
    (derivable true true = false ∧ (derivable f false = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BreadParchedGrainAndStalks
