import VerifiedTalmud.Catalog
/-! 99a:4. The objection supposes both wool and dyes were the owner’s losses and adds their values in whole monetary units. The closing wording describes rejection of a proof. It supplies no independent decision on artisan ownership. -/
namespace Talmud.TheOmittedCostOfDyes
open Catalog

def words : List String := ["אי", "הכי", "נותן", "לו", "דמי", "צמרו", "וסמנין", "מיבעי", "ליה", "אלא", "שמואל", "דחויי", "קא", "מדחי", "ליה"]

abbrev payment (wool dyes : Nat) := wool + dyes
abbrev reply := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  false

theorem textualCase (w d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 7 = ["נותן", "לו", "דמי", "צמרו", "וסמנין", "מיבעי", "ליה"]) ∧
    (payment w d > w ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold payment; omega

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 6 = ["אלא", "שמואל", "דחויי", "קא", "מדחי", "ליה"]) ∧
    (reply = ["שמואל","דחויי","קא","מדחי","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOmittedCostOfDyes
