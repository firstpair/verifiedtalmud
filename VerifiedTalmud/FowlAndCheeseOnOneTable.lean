import VerifiedTalmud.Catalog
/-! 13a:4. The first flag marks the view of Beit Hillel, the second eating them together. Beit Shammai let fowl go up on the table with cheese though not eaten with it; Beit Hillel forbid even that. The first flag marks two minds that can remind each other, the second the same concern. With fowl and cheese there is no second mind, so the cases differ; with husband and wife there are two. -/
namespace Talmud.FowlAndCheeseOnOneTable
open Catalog

def words : List String := ["איבעיא", "להו", "נדה", "מהו", "שתישן", "עם", "בעלה", "היא", "בבגדה", "והוא", "בבגדו", "אמר", "רב", "יוסף", "ת\"ש", "העוף", "עולה", "עם", "הגבינה", "על", "השלחן", "ואינו", "נאכל", "דברי", "ב\"ש", "ב\"ה", "אומר", "לא", "עולה", "ולא", "נאכל", "שאני", "התם", "דליכא", "דיעות"]

abbrev onTable (hillelView eaten : Bool) : Bool := !hillelView && !eaten
abbrev comparable (twoMinds sameConcern : Bool) : Bool := !twoMinds && sameConcern

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 8 = ["העוף", "עולה", "עם", "הגבינה", "על", "השלחן", "ואינו", "נאכל"]) ∧
    (onTable false false = true ∧ onTable true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 4 = ["שאני", "התם", "דליכא", "דיעות"]) ∧
    (comparable true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FowlAndCheeseOnOneTable
