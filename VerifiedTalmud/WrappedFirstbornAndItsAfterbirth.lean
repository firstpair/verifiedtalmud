import VerifiedTalmud.Catalog
/-! 70a:13–14. The first flag marks the natural manner of birth, the second a wrapping between the fetus and the womb. Rava asks about one wrapped in fiber or in a cloak, which is not the natural way. Its own afterbirth is the natural way, so it raises no question; the question is only about another afterbirth. -/
namespace Talmud.WrappedFirstbornAndItsAfterbirth
open Catalog

def paragraph13 : List String := ["בעי", "רבא", "כרכו", "בסיב", "מהו", "בטליתו", "מהו"]
def paragraph14 : List String := ["בשליתו", "מהו", "בשליתו", "אורחיה", "הוא", "אלא", "בשליא", "אחרת", "מהו"]

def words : List String := paragraph13 ++ paragraph14
abbrev raisesDilemma (natural foreignWrap : Bool) : Bool := foreignWrap && !natural

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["בעי", "רבא", "כרכו", "בסיב", "מהו", "בטליתו", "מהו"]) ∧
    (raisesDilemma false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["בשליתו", "אורחיה", "הוא"]) ∧
    (raisesDilemma true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WrappedFirstbornAndItsAfterbirth
