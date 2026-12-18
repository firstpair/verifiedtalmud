import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StorehouseDisagreement
open Catalog

/- SOURCE: Yoma 11a:7–8.
MODELING: In the two readings discussed before Rav Yehuda, the exemption connected to bathing would imply an ordinary obligation. The alternative denies it even for adornment. Test the ordinary barn and the cited adornment exception as separate uses. -/

def firstView (p : Person) (ordinary : Prop) (due : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (ordinary → due)

def barn (ordinary : Prop) (due : Prop) := ordinary → ¬due

def exception (adornment : Prop) (due : Prop) := adornment → due

def attribution7 : List String := ["תני", "רב", "כהנא", "קמיה", "דרב", "יהודה", "בית", "התבן", "ובית", "הבקר", "ובית", "העצים", "ובית", "האוצרות", "פטורים", "מן", "המזוזה", "מפני", "שהנשים", "נאותות", "בהן", "ומאי", "נאותות", "רוחצות", "א\"ל", "רב", "יהודה", "טעמא", "דרוחצות", "הא", "סתמא", "חייבין", "והתניא", "רפת", "בקר", "פטורה", "מן", "המזוזה"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution7.drop 1).take 2 = ["רב", "כהנא"]) else
  false

theorem sameOrdinaryUse (ordinary : Prop) (due : Prop) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    (firstView «rav-yehudah-b-yechezkel» ordinary due ∧ barn ordinary due ↔ ¬ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold firstView barn at *
  grind

theorem separateUses (ordinary : Prop) (adornment : Prop) (due : Prop) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    (barn ordinary due → exception adornment due → adornment → due ∧ ¬ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold barn exception at *
  grind

end Talmud.StorehouseDisagreement
