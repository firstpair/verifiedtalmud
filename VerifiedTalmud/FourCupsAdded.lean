import VerifiedTalmud.Catalog
/-! 8b:13. The ten cups instituted earlier (8b:12) were increased by four, one each for the city attendants, the city leaders, the Temple and Rabban Gamliel, who made burial simple (taken as plain rabban-gamliel, the Nasi at Yavne). People began drinking and becoming drunk, so the Sages returned the matter to the original ten. -/
namespace Talmud.FourCupsAdded
open Catalog

def words : List String := ["הוסיפו", "עליהם", "ארבעה", "אחד", "כנגד", "חזני", "העיר", "ואחד", "כנגד", "פרנסי", "העיר", "ואחד", "כנגד", "בית", "המקדש", "ואחד", "כנגד", "רבן", "גמליאל", "התחילו", "היו", "שותין", "ומשתכרין", "החזירו", "הדבר", "ליושנה"]

abbrev cups (base added : Nat) : Nat := base + added

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 18).take 1 = ["גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 3 = ["הוסיפו", "עליהם", "ארבעה"]) ∧
    (cups 10 4 = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 23).take 3 = ["החזירו", "הדבר", "ליושנה"]) ∧
    (cups 10 0 = 10 ∧ cups 10 0 < cups 10 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCupsAdded
