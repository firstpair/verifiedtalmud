import VerifiedTalmud.Catalog
/-! 48b:10–11. The flags mark the view that the property of those executed by the king goes to the king, and the purpose of increasing the judges’ anger. On the first view the mention of the king explains how Ahab took the vineyard. The mention of God has no legal effect either; both were said to increase anger. So the mention of the king is explained even if the property goes to the heirs, and without either reason it would be unexplained. -/
namespace Talmud.NavotCursedGodAndKing
open Catalog

def paragraph10 : List String := ["בשלמא", "למאן", "דאמר", "נכסיהן", "למלך", "היינו", "דכתיב", "(מלכים", "א", "כא,", "יג)", "ברך", "נבות", "אלהים", "ומלך", "אלא", "למאן", "דאמר", "נכסיהן", "ליורשין", "למה", "לי", "ומלך"]
def paragraph11 : List String := ["ולטעמיך", "אלהים", "למה", "לי", "אלא", "לאפושי", "ריתחא", "ה\"נ", "לאפושי", "ריתחא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mentionKing (kingInherits addAnger : Bool) : Bool := kingInherits || addAnger

def inPassage (p : Person) : Bool :=
  if p = «navot» then decide ((words.drop 12).take 1 = ["נבות"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «navot» = true ∧
     (words.drop 11).take 4 = ["ברך", "נבות", "אלהים", "ומלך"]) ∧
    (mentionKing true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «navot» = true ∧
     (words.drop 28).take 2 = ["לאפושי", "ריתחא"]) ∧
    (mentionKing k true = true ∧ mentionKing false false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NavotCursedGodAndKing
