import VerifiedTalmud.Catalog
/-! 9a:18–19. The flags mark unwitting and deliberate defilement. The mishna counts him among those who bring for deliberate as for unwitting acts. The flags mark an unwitting act and a forced one. “Unexpectedly” is unwitting and “suddenly” is forced; the verse “and the Lord said suddenly to Moses” illustrates the second. -/
namespace Talmud.SuddenlyUnexpectedlyNazirite
open Catalog

def paragraph18 : List String := ["נזיר", "שנטמא:", "מנלן"]
def paragraph19 : List String := ["דכתיב", "(במדבר", "ו,", "ט)", "וכי", "ימות", "מת", "עליו", "בפתע", "פתאום", "פתע", "זה", "שוגג", "וכן", "הוא", "אומר", "(במדבר", "לה,", "כב)", "אם", "בפתע", "בלא", "איבה", "הדפו", "פתאום", "זה", "אונס", "וכן", "הוא", "אומר", "(במדבר", "יב,", "ד)", "ויאמר", "ה'", "פתאום", "אל", "משה"]

def words : List String := paragraph18 ++ paragraph19
abbrev naziriteBrings (unwitting deliberate : Bool) : Bool := unwitting || deliberate
abbrev covered (unwitting forced : Bool) : Bool := unwitting || forced

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 38).take 3 = ["פתאום", "אל", "משה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 2 = ["נזיר", "שנטמא:"]) ∧
    (naziriteBrings u true = true ∧ naziriteBrings false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 13).take 3 = ["פתע", "זה", "שוגג"] ∧
     (words.drop 27).take 3 = ["פתאום", "זה", "אונס"]) ∧
    (covered u true = true ∧ covered true f = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

end Talmud.SuddenlyUnexpectedlyNazirite
