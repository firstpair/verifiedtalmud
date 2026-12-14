import VerifiedTalmud.Catalog
/-! 5a:4–6. The flags say the bailee denies part of the claim and admits part. Three cows were claimed: of one he says it never was deposited, one died by accident, and one by negligence, for which he admits he must pay. -/
namespace Talmud.FourBaileesAndThreeCows
open Catalog

def paragraph4 : List String := ["ת\"ש", "דתני", "רמי", "בר", "חמא", "ארבעה", "שומרין", "צריכין", "כפירה", "במקצת", "והודאה", "במקצת", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"]
def paragraph5 : List String := ["היכי", "דמי", "לאו", "דא\"ל", "הילך"]
def paragraph6 : List String := ["לא", "דאמר", "ליה", "ג'", "פרות", "מסרתי", "לך", "ומתו", "כולהו", "בפשיעה", "וא\"ל", "איהו", "חדא", "לא", "היו", "דברים", "מעולם", "וחדא", "מתה", "באונס", "וחדא", "מתה", "בפשיעה", "דבעינא", "שלומי", "לך", "דלאו", "הילך", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev oathRequired (deniesPart admitsPart : Bool) : Bool := deniesPart && admitsPart
abbrev admittedCows (claimed denied byAccident : Nat) : Nat := claimed - denied - byAccident

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 4 = ["דתני", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 5).take 7 = ["ארבעה", "שומרין", "צריכין", "כפירה", "במקצת", "והודאה", "במקצת"]) ∧
    (oathRequired true true = true ∧ oathRequired true false = false ∧ oathRequired false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 36).take 10 = ["לא", "היו", "דברים", "מעולם", "וחדא", "מתה", "באונס", "וחדא", "מתה", "בפשיעה"]) ∧
    (admittedCows 3 1 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourBaileesAndThreeCows
