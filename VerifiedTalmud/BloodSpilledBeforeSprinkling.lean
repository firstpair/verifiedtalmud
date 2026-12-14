import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76a:18–20. If the offering were completed for its owner, the principal would have returned to him. The second flag marks blood spilled before it was sprinkled. Both speak of an unblemished animal slaughtered inside the Temple. Rav Dimi has it slaughtered for the owner and Ravin not for the owner. -/
namespace Talmud.BloodSpilledBeforeSprinkling
open Catalog

def paragraph18 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "ר'", "יוחנן", "בשוחט", "תמימים", "מבפנים", "לשם", "בעלים"]
def paragraph19 : List String := ["והרי", "חזרה", "קרן", "לבעלים", "אמר", "רבי", "יצחק", "בר", "אבין", "שנשפך", "הדם"]
def paragraph20 : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "בשוחט", "תמימים", "בפנים", "שלא", "לשם", "בעלים"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev principalReturned (slaughteredForOwner bloodSpilled : Bool) := slaughteredForOwner && !bloodSpilled
abbrev forOwner (reporter : Person) (unblemishedInside : Bool) : Bool := unblemishedInside && (if reporter = «rav-dimi» then true else false)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["יוחנן", "בשוחט", "תמימים", "מבפנים"]) else
  if p = «rabbi-yitzhak-b-avin» then decide ((words.drop 18).take 3 = ["יצחק", "בר", "אבין"]) else
  if p = «ravin» then decide ((words.drop 24).take 2 = ["אתא", "רבין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-b-avin» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 21).take 2 = ["שנשפך", "הדם"]) ∧
    (principalReturned true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-b-avin» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 29).take 6 = ["בשוחט", "תמימים", "בפנים", "שלא", "לשם", "בעלים"]) ∧
    (forOwner «rav-dimi» true = true ∧ forOwner «ravin» true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodSpilledBeforeSprinkling
