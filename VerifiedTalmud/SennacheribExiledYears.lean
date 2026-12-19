import VerifiedTalmud.Catalog
/-! 12b:8–9. Sennacherib to Jeremiah. No. -/
namespace Talmud.SennacheribExiledYears
open Catalog

def paragraph8 : List String := ["הנך", "שני", "דאגלינהו", "סנחריב", "עד", "דאתא", "ירמיה", "אהדרינהו", "לא", "קחשיב", "להו"]
def paragraph9 : List String := ["איבעית", "אימא", "לעולם", "רבנן", "וכי", "קתני", "וכן", "בשניה", "אשארא"]

def words : List String := paragraph8 ++ paragraph9
abbrev counted4682 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «sennacherib» then decide ((words.drop 3).take 1 = ["סנחריב"]) else
  if p = «jeremiah» then decide ((words.drop 6).take 1 = ["ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «sennacherib» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 0).take 8 = ["הנך", "שני", "דאגלינהו", "סנחריב", "עד", "דאתא", "ירמיה", "אהדרינהו"]) ∧
    (counted4682 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sennacherib» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 8).take 3 = ["לא", "קחשיב", "להו"]) ∧
    (counted4682 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SennacheribExiledYears
