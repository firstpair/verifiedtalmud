import VerifiedTalmud.Catalog
/-! 174b:2–3. The first flag marks a debtor who admitted the debt before dying, the second one excommunicated who died so. The two views differ in these cases only. The first flag marks a debtor who died excommunicated, the second Rav Huna son of Rav Yehoshua’s rule. In that case the halakha follows Rav Huna son of Rav Yehoshua. -/
namespace Talmud.RulingAfterDeathInExcommunication
open Catalog

def paragraph2 : List String := ["איכא", "בינייהו", "כשחייב", "מודה", "אי", "נמי", "דשמתוהו", "ומת", "בשמתיה"]
def paragraph3 : List String := ["שלחו", "מתם", "שמתוהו", "ומת", "בשמתיה", "הלכתא", "כרב", "הונא", "בריה", "דרב", "יהושע"]

def words : List String := paragraph2 ++ paragraph3
abbrev viewsDiffer (admitted excommunicatedDied : Bool) : Bool := admitted || excommunicatedDied
abbrev ruling (excommunicatedDied hunaRule : Bool) : Bool := excommunicatedDied && hunaRule

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 15).take 5 = ["כרב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 4 = ["איכא", "בינייהו", "כשחייב", "מודה"]) ∧
    (viewsDiffer true e = true ∧ viewsDiffer false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 11).take 9 = ["שמתוהו", "ומת", "בשמתיה", "הלכתא", "כרב", "הונא", "בריה", "דרב", "יהושע"]) ∧
    (ruling true true = true ∧ ruling false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RulingAfterDeathInExcommunication
