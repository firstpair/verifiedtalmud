import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15a:14. Rav Pappa’s inclusive threshold admits a case excluded by Rav Huna bar Rav Yehoshua exactly when open and standing widths are equal. In integer units the stricter test after adding one unit of standing material is equivalent to the inclusive test before the addition. -/
namespace Talmud.RavPappaOnEqualGaps
open Catalog

def words : List String := ["גמ׳", "לימא", "תיהוי", "תיובת'", "דרב", "הונא", "בריה", "דרב", "יהושע", "דאתמר", "פרוץ", "כעומד", "רב", "פפא", "אמר", "מותר", "ורב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור"]

def permissive (gap solid : Nat) := gap ≤ solid
def strict (gap solid : Nat) := gap < solid

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 5 = ["דרב", "הונא", "בריה", "דרב", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehoshua-father-of-rav-huna» then decide ((words.drop 6).take 4 = ["בריה", "דרב", "יהושע", "דאתמר"]) else
  false

theorem textualCase (g s : Nat) :
    (participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 10).take 13 = ["פרוץ", "כעומד", "רב", "פפא", "אמר", "מותר", "ורב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור"]) ∧
    ((permissive g s ∧ ¬ strict g s) ↔ g = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold permissive strict
  omega

theorem consequence (g s : Nat) :
    (participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 10).take 6 = ["פרוץ", "כעומד", "רב", "פפא", "אמר", "מותר"] ∧
     (words.drop 16).take 7 = ["ורב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור"]) ∧
    (strict g (s+1) ↔ permissive g s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold strict permissive
  omega

end Talmud.RavPappaOnEqualGaps
