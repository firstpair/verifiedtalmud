import VerifiedTalmud.Catalog
/-! 100a:4–5. Roots that rise upward are forbidden and those that fall downward permitted by all; sideways roots are the dispute of Rabba and Rav Sheshet. The flags mark rising and falling roots. They disagree likewise about a tree in a ditch and in a corner between walls, where the roots are partly hidden, the same undecided case. -/
namespace Talmud.RootsRisingFallingOrSideways
open Catalog

def paragraph4 : List String := ["דדמו", "כמשוניתא", "דסלקין", "לעילא", "אסורין", "דנחתין", "לתתאי", "שרו", "לצדדין", "פלוגתא", "דרבה", "ורב", "ששת"]
def paragraph5 : List String := ["וכן", "אניגרא", "וכן", "בקרן", "זוית"]

def words : List String := paragraph4 ++ paragraph5
abbrev rootUse (rising falling : Bool) : String := if rising then "forbidden" else if falling then "permitted" else "disputed"

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["דרבה"]) else
  if p = «rav-sheshet» then decide ((words.drop 11).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 6 = ["דסלקין", "לעילא", "אסורין", "דנחתין", "לתתאי", "שרו"]) ∧
    (rootUse true false = "forbidden" ∧ rootUse false true = "permitted" ∧ rootUse false false = "disputed") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 5 = ["וכן", "אניגרא", "וכן", "בקרן", "זוית"]) ∧
    (rootUse false false = "disputed") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RootsRisingFallingOrSideways
