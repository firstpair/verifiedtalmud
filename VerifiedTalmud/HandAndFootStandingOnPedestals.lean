import VerifiedTalmud.Catalog
/-! 42a:7–8. The mishna forbids them because such shapes are worshipped. The flags mark a broken fragment and an object standing on its pedestal. They stand on their pedestals, so they are whole objects of worship, not fragments; a fragment lying loose is not forbidden. -/
namespace Talmud.HandAndFootStandingOnPedestals
open Catalog

def paragraph7 : List String := ["איתיביה", "מצא", "תבנית", "יד", "תבנית", "רגל", "הרי", "אלו", "אסורין", "מפני", "שכיוצא", "בהן", "נעבד", "אמאי", "הא", "שברים", "נינהו"]
def paragraph8 : List String := ["הא", "תרגמה", "שמואל", "בעומדין", "על", "בסיסן"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenFind (fragment onPedestal : Bool) : Bool := !fragment || onPedestal

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 8 = ["מצא", "תבנית", "יד", "תבנית", "רגל", "הרי", "אלו", "אסורין"]) ∧
    (forbiddenFind false true = true ∧ forbiddenFind false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 6 = ["הא", "תרגמה", "שמואל", "בעומדין", "על", "בסיסן"]) ∧
    (forbiddenFind true true = true ∧ forbiddenFind true false = false ∧ forbiddenFind false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HandAndFootStandingOnPedestals
