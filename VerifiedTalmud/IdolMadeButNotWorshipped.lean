import VerifiedTalmud.Catalog
/-! 56b:10–11. View 1 reads the verse that says they made the calf; view 2 reads the verse about following after the command. A gentile who made an idol and did not bow is liable only under view 1. -/
namespace Talmud.IdolMadeButNotWorshipped
open Catalog

def paragraph10 : List String := ["רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי", "חד", "אמר", "(שמות", "לב,", "ח)", "סרו", "מהר", "מן", "הדרך", "אשר", "צויתים", "עשו", "להם", "וגו'", "וחד", "אמר", "(הושע", "ה,", "יב)", "עשוק", "אפרים", "רצוץ", "משפט", "כי", "הואיל", "הלך", "אחרי", "צו"]
def paragraph11 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "עכו\"ם", "שעשה", "ע\"ז", "ולא", "השתחוה", "לה", "למאן", "דאמר", "עשו", "משעת", "עשייה", "מיחייב", "למאן", "דאמר", "כי", "הואיל", "הלך", "עד", "דאזיל", "בתרה", "ופלח", "לה"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableForIdol (view : Nat) (made served : Bool) := if view = 1 then made else served

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 2).take 4 = ["ורב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 11).take 8 = ["סרו", "מהר", "מן", "הדרך", "אשר", "צויתים", "עשו", "להם"]) ∧
    (liableForIdol 1 true s = true ∧ liableForIdol 2 m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 44).take 6 = ["למאן", "דאמר", "עשו", "משעת", "עשייה", "מיחייב"]) ∧
    (liableForIdol 1 true false = true ∧ liableForIdol 2 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolMadeButNotWorshipped
