import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:10–12. Code the husband’s prospect as one and the wife’s as two. Rav Pappa also assesses by the wife, and adds her marriage settlement. -/
namespace Talmud.AssessingKetubahProspect
open Catalog

def paragraph10 : List String := ["גמ׳", "כיצד", "שמין", "אמר", "רב", "חסדא", "בבעל"]
def paragraph11 : List String := ["רב", "נתן", "בר", "אושעיא", "אומר", "באשה"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "באשה", "ובכתובתה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev basis (p : Person) : Nat := if p = «rav-chisda» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rav-natan-b-oshaya» then decide ((words.drop 7).take 4 = ["רב", "נתן", "בר", "אושעיא"]) else
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 1).take 6 = ["כיצד", "שמין", "אמר", "רב", "חסדא", "בבעל"]) ∧
    (basis «rav-chisda» = 1 ∧ basis «rav-natan-b-oshaya» = 2 ∧ basis «rav-chisda» ≠ basis «rav-natan-b-oshaya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["אמר", "רב", "פפא", "באשה", "ובכתובתה:"]) ∧
    (basis «rav-pappa» = basis «rav-natan-b-oshaya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AssessingKetubahProspect
