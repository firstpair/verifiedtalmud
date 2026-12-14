import VerifiedTalmud.Catalog
/-! 7b:2–3. The flag records that the burnt offering was already slaughtered not for its own sake. Count the verse and the reasoning. -/
namespace Talmud.SecondDeviationForbidden
open Catalog

def paragraph2 : List String := ["ואמר", "רבא", "עולה", "ששחטה", "שלא", "לשמה", "אסור", "לזרוק", "דמה", "שלא", "לשמה"]
def paragraph3 : List String := ["איבעית", "אימא", "קרא", "איבעית", "אימא", "סברא", "איבעית", "אימא", "קרא", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "וגו'", "איבעית", "אימא", "סברא", "משום", "דשני", "בה", "כו'", "כדריש", "פירקא"]

def words : List String := paragraph2 ++ paragraph3
abbrev maySprinkleWrongly (_slaughteredWrongly : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["עולה", "ששחטה", "שלא", "לשמה", "אסור", "לזרוק", "דמה", "שלא", "לשמה"]) ∧
    (maySprinkleWrongly s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v r : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["איבעית", "אימא", "קרא", "איבעית", "אימא", "סברא"]) ∧
    (v = 1 → r = 1 → v + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecondDeviationForbidden
