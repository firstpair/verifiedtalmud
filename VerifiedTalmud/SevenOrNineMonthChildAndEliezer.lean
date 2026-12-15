import VerifiedTalmud.Catalog
/-! 17b:16–17. The flags mark that the child could be a nine-month child of the first husband and that it could be a seven-month child of the levir. When both are possible the paternity is uncertain, so he divorces her and the child is fit. The flags mark Rabbi Eliezer’s view and a doubt between two pieces. The Rabbis require two pieces for a provisional guilt offering; Rabbi Eliezer requires it even without them, and the baraita follows him. -/
namespace Talmud.SevenOrNineMonthChildAndEliezer
open Catalog

def paragraph16 : List String := ["איתיביה", "ספק", "בן", "תשעה", "לראשון", "או", "בן", "שבעה", "לאחרון", "יוציא", "והולד", "כשר"]
def paragraph17 : List String := ["וחייב", "באשם", "תלוי", "הא", "מני", "רבי", "אליעזר", "היא"]

def words : List String := paragraph16 ++ paragraph17
abbrev uncertainFather (couldBeFirst couldBeSecond : Bool) := couldBeFirst && couldBeSecond
abbrev bringsProvisionalGuilt (eliezerView twoPieces : Bool) := eliezerView || twoPieces

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["ספק", "בן", "תשעה", "לראשון", "או", "בן", "שבעה", "לאחרון"]) ∧
    (uncertainFather true true = true ∧ uncertainFather false s = false ∧ uncertainFather f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (e t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 5 = ["הא", "מני", "רבי", "אליעזר", "היא"]) ∧
    (bringsProvisionalGuilt true t = true ∧ bringsProvisionalGuilt false false = false ∧ bringsProvisionalGuilt e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

end Talmud.SevenOrNineMonthChildAndEliezer
