import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 174a:8–10. The first flag selects that report, the second records that the guarantor took the money and handed it over himself. Rava singles out this formula from the ordinary guarantees. The debtor is released only when the guarantor takes and gives with his own hand. -/
namespace Talmud.GiveHimAndIWillGive
open Catalog

def paragraph8 : List String := ["רבא", "אמר", "כולן", "לשון", "ערבות", "הן", "בר", "מתן", "לו", "ואני", "נותן"]
def paragraph9 : List String := ["א\"ל", "מר", "בר", "אמימר", "לרב", "אשי", "הכי", "אמר", "אבא", "תן", "לו", "ואני", "נותן", "אין", "למלוה", "על", "הלוה", "כלום"]
def paragraph10 : List String := ["ולא", "היא", "לא", "מיפטר", "לוה", "מיניה", "דמלוה", "עד", "שישא", "ויתן", "ביד"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev debtorReleased (fathersReport handedByGuarantor : Bool) := fathersReport || handedByGuarantor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "כולן"]) else
  if p = «mar-b-ameimar» then decide ((words.drop 12).take 3 = ["מר", "בר", "אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 9 = ["תן", "לו", "ואני", "נותן", "אין", "למלוה", "על", "הלוה", "כלום"]) ∧
    (debtorReleased true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 9 = ["לא", "מיפטר", "לוה", "מיניה", "דמלוה", "עד", "שישא", "ויתן", "ביד"]) ∧
    (debtorReleased false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GiveHimAndIWillGive
