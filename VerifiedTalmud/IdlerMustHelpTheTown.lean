import VerifiedTalmud.Catalog
/-! 55a:8. Rav Ashi: an idler without income in the town must contribute where the town obtained relief for him. The first flag marks relief obtained by the town, the second collectors who overlooked him on their own. If the collectors did not pursue him, that is help from Heaven and he need not volunteer his share. -/
namespace Talmud.IdlerMustHelpTheTown
open Catalog

def words : List String := ["ואמר", "רב", "אשי", "פרדכת", "מסייע", "מתא", "וה\"מ", "דאצילתיה", "מתא", "אבל", "אנדיסקי", "סיעתא", "דשמיא", "היא"]

abbrev idlerPays (townSecuredRelief collectorsOverlooked : Bool) : Bool := townSecuredRelief && !collectorsOverlooked

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 3 = ["פרדכת", "מסייע", "מתא"]) ∧
    (idlerPays true false = true ∧ idlerPays false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 5 = ["אבל", "אנדיסקי", "סיעתא", "דשמיא", "היא"]) ∧
    (idlerPays t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IdlerMustHelpTheTown
