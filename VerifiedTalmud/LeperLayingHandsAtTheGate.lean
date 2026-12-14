import VerifiedTalmud.Catalog
/-! 33a:8–10. The flags mark laying hands on the leper’s guilt offering and slaughter right after laying, each as Torah law. If immediacy is only rabbinic, nothing requires the leper to enter the courtyard. If laying hands is only rabbinic, he again need not enter; only if both were Torah law would he have to. -/
namespace Talmud.LeperLayingHandsAtTheGate
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אדא", "בר", "מתנה", "גזירה", "שמא", "ירבה", "בפסיעות", "איכא", "דאמרי", "אמר", "רב", "אדא", "בר", "מתנה", "סמיכת", "אשם", "מצורע", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "לאו", "דאורייתא"]
def paragraph9 : List String := ["מיתיבי", "וסמך", "ושחט", "מה", "סמיכה", "בטהורין", "אף", "שחיטה", "בטהורין", "ואי", "אמרת", "לאו", "דאורייתא", "בטמאין", "נמי", "משכחת", "לה"]
def paragraph10 : List String := ["אלא", "איפוך", "סמיכת", "אשם", "מצורע", "לאו", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "דאורייתא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mustEnterCourt (layingIsTorah immediacyIsTorah : Bool) := layingIsTorah && immediacyIsTorah

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 1).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 20).take 5 = ["ותכף", "לסמיכה", "שחיטה", "לאו", "דאורייתא"]) ∧
    (mustEnterCourt l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 44).take 9 = ["סמיכת", "אשם", "מצורע", "לאו", "דאורייתא", "ותכף", "לסמיכה", "שחיטה", "דאורייתא"]) ∧
    (mustEnterCourt false i = false ∧ mustEnterCourt true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LeperLayingHandsAtTheGate
