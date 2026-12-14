import VerifiedTalmud.Catalog
/-! 73b:18. The flags mark the oath and the eating. The Rabbis hold him liable for the oath offering; Rabbi Shimon exempts him, since he is already sworn from Sinai. Rabbi Shimon of the Mishnah is Rabbi Shimon bar Yoḥai. Carcasses, torn animals, creeping things and crawling things: four kinds, one each. -/
namespace Talmud.OathAgainstForbiddenFoods
open Catalog

def words : List String := ["אי", "הכי", "לא", "ניחייב", "עליה", "קרבן", "שבועה", "אלמא", "תנן", "שבועה", "שלא", "אוכל", "ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "חייב", "ורבי", "שמעון", "פוטר"]

abbrev liableRabbis (swore ate : Bool) : Bool := swore && ate
abbrev listed (a b c d : Nat) : Nat := a + b + c + d

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 3 = ["ורבי", "שמעון", "פוטר"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["שבועה", "שלא", "אוכל", "ואכל"]) ∧
    (liableRabbis s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["נבילות", "וטריפות", "שקצים", "ורמשים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → listed a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

end Talmud.OathAgainstForbiddenFoods
