import VerifiedTalmud.Catalog
/-! 12b:4–5. The first flag marks the killer standing on the trunk inside the city and the second that he can be reached with arrows or stones on the branches. On the trunk no one may kill him. The first flag marks a trunk inside the city and the second the view that the trunk is a ladder to the branches. Branches are protected only on that view. -/
namespace Talmud.TreeAtTheCityOfRefuge
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "בעיקרו", "דכולי", "עלמא", "לא", "פליגי", "דלא", "מצי", "קטיל", "קאי", "בנופו", "ויכול", "להורגו", "בחצים", "ובצרורות", "דכ\"ע", "לא", "פליגי", "דמצי", "קטיל", "ליה"]
def paragraph5 : List String := ["כי", "פליגי", "במהוי", "עיקרו", "דרגא", "לנופו", "מר", "סבר", "הוי", "עיקרו", "דרגא", "לנופו", "ומר", "סבר", "לא", "הוי", "עיקרו", "דרגא", "לנופו"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayKill (onTrunk reachable : Bool) := !onTrunk && reachable
abbrev branchProtected (trunkInside trunkIsLadder : Bool) := trunkInside && trunkIsLadder

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["בעיקרו", "דכולי", "עלמא", "לא", "פליגי", "דלא", "מצי", "קטיל"]) ∧
    (mayKill true r = false ∧ mayKill false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["כי", "פליגי", "במהוי", "עיקרו", "דרגא", "לנופו"]) ∧
    (branchProtected t l = true ↔ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.TreeAtTheCityOfRefuge
