import VerifiedTalmud.Catalog
/-! 14b:4–5. The first flag marks payment by money appraisal, the second paying by swapping the damaged items. Rav Yehuda says the appraisal is only in money. One does not say that the cow goes for the cloak and the cloak for the cow; each is appraised in money. -/
namespace Talmud.AppraisalOnlyInMoney
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יהודה", "שום", "זה", "לא", "יהא", "אלא", "בכסף"]
def paragraph5 : List String := ["תנינא", "להא", "דתנו", "רבנן", "פרה", "שהזיקה", "טלית", "וטלית", "שהזיקה", "פרה", "אין", "אומרים", "תצא", "פרה", "בטלית", "וטלית", "בפרה", "אלא", "שמין", "אותה", "בדמים"]

def words : List String := paragraph4 ++ paragraph5
abbrev paidByAppraisal (appraised swapItems : Bool) : Bool := appraised && !swapItems
abbrev ruler : Person := «rav-yehudah-b-yechezkel»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 6 = ["שום", "זה", "לא", "יהא", "אלא", "בכסף"]) ∧
    (ruler = «rav-yehudah-b-yechezkel» ∧ paidByAppraisal true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 5 = ["אין", "אומרים", "תצא", "פרה", "בטלית"]) ∧
    (paidByAppraisal true true = false ∧ paidByAppraisal false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppraisalOnlyInMoney
