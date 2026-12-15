import VerifiedTalmud.Catalog
/-! 9a:9–10. Language 0 is Hebrew, 1 Greek, 2 any other; the flag says the item is a Torah scroll. Hebrew is always permitted; Greek only for a Torah scroll, on the view Rabbi Yehuda reports. Rabbi Yehuda (ben Ilai, the Tanna) says the permission of Greek covered only a Torah scroll; other languages were not permitted at all. -/
namespace Talmud.GreekOnlyForATorahScroll
open Catalog

def paragraph9 : List String := ["והכתיב", "והיו", "אלא", "אימא", "ספרים", "נכתבים", "בכל", "לשון", "ורבותינו", "התירו", "יונית", "התירו", "מכלל", "דתנא", "קמא", "אסר"]
def paragraph10 : List String := ["אלא", "אימא", "רבותינו", "לא", "התירו", "שיכתבו", "אלא", "יונית", "ותניא", "א\"ר", "יהודה", "אף", "כשהתירו", "רבותינו", "יונית", "לא", "התירו", "אלא", "בספר", "תורה"]

def words : List String := paragraph9 ++ paragraph10
abbrev permitted (lang : Nat) (torahScroll : Bool) : Bool := lang == 0 || (lang == 1 && torahScroll)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 1 = ["יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 3 = ["ורבותינו", "התירו", "יונית"]) ∧
    (permitted 1 t = t ∧ permitted 0 t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 9 = ["אף", "כשהתירו", "רבותינו", "יונית", "לא", "התירו", "אלא", "בספר", "תורה"]) ∧
    (permitted 1 false = false ∧ permitted 2 true = false ∧ permitted 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreekOnlyForATorahScroll
