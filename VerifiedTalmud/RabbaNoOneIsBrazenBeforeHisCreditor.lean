import VerifiedTalmud.Catalog
/-! 18a:9. The flags mark admitting part of the claim and denying the rest. Only a partial admission brings the oath. The flags mark a wish to deny the whole debt and being brazen enough to do so. Rabba: the borrower would like to deny all of it, but no one is brazen before his creditor, so he admits part. -/
namespace Talmud.RabbaNoOneIsBrazenBeforeHisCreditor
open Catalog

def words : List String := ["אלא", "הכא", "בדרבה", "קמיפלגי", "דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו", "והאי", "בכולה", "בעי", "דלכפריה", "והאי", "דלא", "כפר", "ליה", "משום", "דאין", "אדם", "מעיז", "פניו", "הוא"]

abbrev oathRequired (admitsPart deniesRest : Bool) := admitsPart && deniesRest
abbrev deniesAll (wantsToDeny brazen : Bool) := wantsToDeny && brazen

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["רבה"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 8 = ["מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע"]) ∧
    (oathRequired true true = true ∧ oathRequired false d = false ∧ oathRequired a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 8 = ["חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו"]) ∧
    (deniesAll true false = false ∧ deniesAll true true = true ∧ deniesAll false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbaNoOneIsBrazenBeforeHisCreditor
