import VerifiedTalmud.Catalog
/-! 121a:14. Record the two applications as stated. Each is the object of the other’s verse. -/
namespace Talmud.VersesAppliedToEachOther
open Catalog

def words : List String := ["קרי", "שמואל", "עליה", "דרב", "(משלי", "יב,", "כא)", "לא", "יאונה", "לצדיק", "כל", "און", "קרי", "רב", "עליה", "דשמואל", "(משלי", "יא,", "יד)", "ותשועה", "ברוב", "יועץ"]

abbrev appliesVerseTo (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rav» else if p = «rav» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["שמואל", "עליה"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["קרי", "שמואל", "עליה", "דרב"]) ∧
    (appliesVerseTo «shmuel-(amora)» = some «rav» ∧ appliesVerseTo «rav» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["קרי", "רב", "עליה", "דשמואל"]) ∧
    (appliesVerseTo «shmuel-(amora)» ≠ appliesVerseTo «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VersesAppliedToEachOther
