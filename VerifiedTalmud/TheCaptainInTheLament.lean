import VerifiedTalmud.Catalog
/-! 91b:1. The world in the preceding line loses its leader. The ship in the parallel clause loses its captain. The second pair is the nautical comparison in the mourners’ speech. -/
namespace Talmud.TheCaptainInTheLament
open Catalog

def words : List String := ["מנהיגו", "ואוי", "לה", "לספינה", "שאבד", "קברינטא"]

abbrev lament380 := [("world","leader"),("ship","captain")]

theorem textualCase  :
    ((words.drop 0).take 6 = ["מנהיגו", "ואוי", "לה", "לספינה", "שאבד", "קברינטא"]) ∧
    (lament380.map Prod.snd = ["leader","captain"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["ואוי", "לה", "לספינה", "שאבד", "קברינטא"]) ∧
    (lament380[1]? = some ("ship","captain")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCaptainInTheLament
