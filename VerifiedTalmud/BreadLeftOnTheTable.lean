import VerifiedTalmud.Catalog
/-! 92a:17–18. The first flag marks leaving bread, the second a whole loaf left with the pieces. Code 0 is no sign of blessing, 1 a blessing, 2 like idol worship. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat of this series of sayings. Pieces left together with a whole loaf are like idol worship; pieces without a whole loaf bring blessing. -/
namespace Talmud.BreadLeftOnTheTable
open Catalog

def paragraph17 : List String := ["ואמר", "רבי", "אלעזר", "כל", "שאינו", "משייר", "פת", "על", "שלחנו", "אינו", "רואה", "סימן", "ברכה", "לעולם", "שנאמר", "אין", "שריד", "לאכלו", "על", "כן", "לא", "יחיל", "טובו"]
def paragraph18 : List String := ["והאמר", "רבי", "אלעזר", "כל", "המשייר", "פתיתים", "על", "שלחנו", "כאילו", "עובד", "ע\"ז", "שנאמר", "(ישעיהו", "סה,", "יא)", "העורכים", "לגד", "שלחן", "והממלאים", "למני", "ממסך", "לא", "קשיא", "הא", "דאיכא", "שלימה", "בהדיה", "הא", "דליכה", "שלימה", "בהדיה"]

def words : List String := paragraph17 ++ paragraph18
abbrev leftover (leaves wholeLoaf : Bool) : Nat := if !leaves then 0 else if wholeLoaf then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 11 = ["כל", "שאינו", "משייר", "פת", "על", "שלחנו", "אינו", "רואה", "סימן", "ברכה", "לעולם"]) ∧
    (leftover false w = 0) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 8 = ["הא", "דאיכא", "שלימה", "בהדיה", "הא", "דליכה", "שלימה", "בהדיה"]) ∧
    (leftover true true = 2 ∧ leftover true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadLeftOnTheTable
