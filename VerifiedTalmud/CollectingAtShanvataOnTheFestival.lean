import VerifiedTalmud.Catalog
/-! 10b:13–14. Rav Ashi: he will find the debtors only now, not on other days, so the debt is like merchandise that would be lost and he may go. The flags mark availability now and availability on other days. A baraita likewise permits going, even to an idolatrous fair, to recover a loss. The flags mark recovering a loss and a fair. -/
namespace Talmud.CollectingAtShanvataOnTheFestival
open Catalog

def paragraph13 : List String := ["רבינא", "הוה", "מסיק", "זוזי", "בבני", "אקרא", "דשנואתא", "אתא", "לקמיה", "דרב", "אשי", "א\"ל", "מהו", "למיזל", "האידנא", "עלייהו", "א\"ל", "כיון", "דהאידנא", "הוא", "דמשכחת", "להו", "ביומי", "אחריני", "לא", "משכחת", "להו", "כפרקמטיא", "האבד", "דמי", "ושרי"]
def paragraph14 : List String := ["תניא", "נמי", "גבי", "ע\"ז", "כי", "האי", "גוונא", "הולכין"]

def words : List String := paragraph13 ++ paragraph14
abbrev permitted (onlyNow otherDays : Bool) := onlyNow && !otherDays
abbrev mayAttend (recoverLoss fair : Bool) := recoverLoss || !fair

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "הוה", "מסיק"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 3 = ["לקמיה", "דרב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 4 = ["כפרקמטיא", "האבד", "דמי", "ושרי"]) ∧
    (permitted true false = true ∧ permitted a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 4 = ["כי", "האי", "גוונא", "הולכין"]) ∧
    (mayAttend true f = true ∧ mayAttend false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CollectingAtShanvataOnTheFestival
