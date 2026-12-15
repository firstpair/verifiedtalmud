import VerifiedTalmud.Catalog
/-! 6a:8–9. The Gemara assumes that a man may seize property on the strength of an uncertain claim. The first flag marks an oath rather than a seizure of money, the second an uncertain claim. People shrink from an oath they are unsure of but not from money they are unsure of, since money can be returned and an oath cannot be taken back. -/
namespace Talmud.OathOfDoubtAndMoneyOfDoubt
open Catalog

def paragraph8 : List String := ["ולאו", "אמרינן", "תפיס", "ממונא", "מספיקא", "משתבע", "נמי", "מספק"]
def paragraph9 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "פרשי", "אינשי", "מספק", "שבועה", "ולא", "פרשי", "מספק", "ממונא", "מאי", "טעמא", "ממון", "איתיה", "בחזרה", "שבועה", "ליתיה", "בחזרה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev wouldAct (isOath doubtful : Bool) : Bool := !(isOath && doubtful)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 9).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 0).take 5 = ["ולאו", "אמרינן", "תפיס", "ממונא", "מספיקא"]) ∧
    (wouldAct false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 14).take 8 = ["פרשי", "אינשי", "מספק", "שבועה", "ולא", "פרשי", "מספק", "ממונא"]) ∧
    (wouldAct true true = false ∧ wouldAct true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOfDoubtAndMoneyOfDoubt
