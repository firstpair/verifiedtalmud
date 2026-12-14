import VerifiedTalmud.Catalog
/-! 51b:20–21. Two. By Torah law the offering came from the public; the court moved it to the heirs, then back to the public. The number counts the stages from zero. When they saw that the heirs neglected it, they returned the offering to the public funds, as at first. -/
namespace Talmud.TwoEnactmentsForTheHighPriestsOffering
open Catalog

def paragraph20 : List String := ["א\"ר", "אבהו", "שני", "תקנות", "הוו"]
def paragraph21 : List String := ["דאורייתא", "מדציבור", "כיון", "דחזו", "דקא", "מידחקא", "לישכה", "תקינו", "דלגבי", "מיורשים", "כיון", "דחזו", "דקא", "פשעי", "בה", "אוקמוה", "אדאורייתא"]

def words : List String := paragraph20 ++ paragraph21
abbrev payer (stage : Nat) : String := if stage = 1 then "heirs" else "public"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 3 = ["אבהו", "שני", "תקנות"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 3 = ["שני", "תקנות", "הוו"]) ∧
    (payer 0 = "public" ∧ payer 1 = "heirs" ∧ payer 2 = "public") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 7 = ["כיון", "דחזו", "דקא", "פשעי", "בה", "אוקמוה", "אדאורייתא"]) ∧
    (payer 2 = payer 0 ∧ payer 1 ≠ payer 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoEnactmentsForTheHighPriestsOffering
