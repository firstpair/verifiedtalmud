import VerifiedTalmud.Catalog
/-! 11a:4. In Reish Lakish’s proof text Joseph already had two sons. With that count fixed, the restriction in this teaching turns on the onset of famine alone. Applying the stated exception for the childless, increasing the count by one changes the rule in a famine year precisely when the previous count was zero. -/
namespace Talmud.JosephBeforeTheFamine
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "אסור", "לאדם", "לשמש", "מטתו", "בשני", "רעבון", "שנאמר", "(בראשית", "מא,", "נ)", "וליוסף", "ילד", "שני", "בנים", "בטרם", "תבוא", "שנת", "הרעב", "תנא", "חסוכי", "בנים", "משמשין", "מטותיהן", "בשני", "רעבון"]

def restriction (famine : Bool) (children : Nat) := famine = true ∧ 0 < children

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «joseph» then decide ((words.drop 13).take 1 = ["וליוסף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 13).take 8 = ["וליוסף", "ילד", "שני", "בנים", "בטרם", "תבוא", "שנת", "הרעב"]) ∧
    (restriction f 2 ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  simp [restriction]

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 21).take 7 = ["תנא", "חסוכי", "בנים", "משמשין", "מטותיהן", "בשני", "רעבון"]) ∧
    ((¬ restriction true n ∧ restriction true (n+1)) ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold restriction
  simp <;> omega

end Talmud.JosephBeforeTheFamine
