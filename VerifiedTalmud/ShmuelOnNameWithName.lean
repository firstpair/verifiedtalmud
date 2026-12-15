import VerifiedTalmud.Catalog
/-! 56a:4–5. The first flag marks that he cursed, the second that he cursed the Name with the Name. He is liable only when both hold. The verse says “ve-nokev” and again “be-nokvo”: the root is doubled, so the Name must be cursed with the Name. -/
namespace Talmud.ShmuelOnNameWithName
open Catalog

def paragraph4 : List String := ["גמ׳", "תנא", "עד", "שיברך", "שם", "בשם"]
def paragraph5 : List String := ["מנהני", "מילי", "אמר", "שמואל", "דאמר", "קרא", "(ויקרא", "כד,", "טז)", "ונוקב", "שם", "וגו'", "בנקבו", "שם", "יומת"]

def words : List String := paragraph4 ++ paragraph5
abbrev blasphemyLiable (curses nameWithName : Bool) : Bool := curses && nameWithName
abbrev doubled (times : Nat) : Bool := decide (2 ≤ times)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (c n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 5 = ["תנא", "עד", "שיברך", "שם", "בשם"]) ∧
    (blasphemyLiable c n = true ↔ c = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 3 = ["בנקבו", "שם", "יומת"]) ∧
    (doubled 2 = true ∧ doubled 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelOnNameWithName
