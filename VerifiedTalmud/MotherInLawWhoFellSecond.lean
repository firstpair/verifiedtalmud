import VerifiedTalmud.Catalog
/-! 28a:9–10. The first flag says the yevama was permitted when she fell to him, the second that she was forbidden in between. A yevama permitted, then forbidden and permitted again returns to her first permission; without a first permission she does not. The flag says the forbidden-in-between state is present. On Rav Pappa’s reading the sister who is not the mother-in-law fell first, so the mother-in-law was already the sister of a bound yevama when she fell and was never permitted; she does not return to a permission she never had. -/
namespace Talmud.MotherInLawWhoFellSecond
open Catalog

def paragraph9 : List String := ["ואמאי", "ליקו", "חתן", "לייבם", "הך", "דאינה", "חמותו", "ברישא", "ותהוי", "חמותו", "לגבי", "אידך", "כיבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה", "תחזור", "להיתרה", "הראשון"]
def paragraph10 : List String := ["א\"ר", "פפא", "כגון", "דנפלה", "הך", "דאינה", "חמותו", "ברישא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev returnsToPermission (permittedAtFall forbiddenMeanwhile : Bool) : Bool := permittedAtFall
abbrev motherInLawPermittedAtFall (otherSisterFellFirst : Bool) : Bool := !otherSisterFellFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 20).take 3 = ["א\"ר", "פפא", "כגון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 5 = ["כיבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה"]) ∧
    (returnsToPermission true f = true ∧ returnsToPermission false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 5 = ["כגון", "דנפלה", "הך", "דאינה", "חמותו"]) ∧
    (returnsToPermission (motherInLawPermittedAtFall true) f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MotherInLawWhoFellSecond
