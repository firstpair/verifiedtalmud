import VerifiedTalmud.Catalog
/-! 13b:11. The flags mark that the sinner is liable to karet and that repentance exempts him from it. Karet can fall away by repentance, so flogging is not a second punishment. The flags mark that he is flogged and that he has repented. At the time of flogging he has not yet repented, so karet still stands and he would be punished twice. -/
namespace Talmud.FloggedBeforeRepentance
open Catalog

def words : List String := ["ולרבי", "עקיבא", "אי", "הכי", "חייבי", "כריתות", "נמי", "מאי", "אמרת", "שאם", "עשו", "תשובה", "השתא", "מיהת", "לא", "עבדי"]

abbrev doublePunished (flogged repented : Bool) : Bool := flogged && !repented
abbrev akivaFlogs (karetLiable repentanceExempts : Bool) : Bool := karetLiable && repentanceExempts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ולרבי", "עקיבא", "אי"]) else
  false

theorem textualCase (k r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 3 = ["שאם", "עשו", "תשובה"]) ∧
    (akivaFlogs k r = true ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (f r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 4 = ["השתא", "מיהת", "לא", "עבדי"]) ∧
    (doublePunished f r = true ↔ f = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.FloggedBeforeRepentance
