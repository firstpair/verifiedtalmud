import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BanquetRatio
open Catalog
set_option autoImplicit false

def banquet (p : Person) (f d : Nat) := p=«rabbi-meir» ∧ (d<f)

def attribution17 : List String := ["(שם,", "ח)", "והשתיה", "כדת", "(אין", "אונס)", "מאי", "כדת", "א\"ר", "חנן", "משום", "ר\"מ", "כדת", "של", "תורה", "מה", "דת", "של", "תורה", "אכילה", "מרובה", "משתיה", "אף", "סעודתו", "של", "אותו", "רשע", "אכילה", "מרובה", "משתיה"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((attribution17.drop 9).take 1 = ["חנן"]) else
  if p = «ahasuerus» then decide ((attribution17.drop 23).take 4 = ["סעודתו", "של", "אותו", "רשע"]) else
  false

theorem dominance (f d : Nat) (x : banquet «rabbi-meir» f d) : (participant «rebbi-hanan» = true ∧
     participant «ahasuerus» = true) ∧
    (d+d<f+d ∧ f+d<f+f) := by
  refine ⟨by decide, ?_⟩
  unfold banquet at *
  grind

theorem combine (f d a b : Nat) (x : banquet «rabbi-meir» f d) (k : banquet «rabbi-meir» a b) : (participant «rebbi-hanan» = true ∧
     participant «ahasuerus» = true) ∧
    (banquet «rabbi-meir» (f+a) (d+b) ∧ (f+a)-(d+b)=(f-d)+(a-b)) := by
  refine ⟨by decide, ?_⟩
  unfold banquet at *
  grind

end Talmud.BanquetRatio
