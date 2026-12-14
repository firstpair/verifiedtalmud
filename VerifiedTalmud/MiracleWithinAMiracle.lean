import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 118b:1. The first flag is cooling the furnace inside; the second is burning outside those who threw the three men in. Both together make a miracle within a miracle. He praised God with the verse on the Lord’s truth, as God kept His word; the count of miracles he was sent to perform is two. -/
namespace Talmud.MiracleWithinAMiracle
open Catalog

def words : List String := ["ואקדיח", "מבחוץ", "ואעשה", "נס", "בתוך", "נס", "אמר", "לו", "הקב\"ה", "רד", "באותה", "שעה", "פתח", "גבריאל", "ואמר", "ואמת", "ה'", "לעולם"]

abbrev miracles (coolInside heatOutside : Bool) : Nat := (if coolInside then 1 else 0) + (if heatOutside then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «gabriel» then decide ((words.drop 13).take 1 = ["גבריאל"]) else
  false

theorem textualCase  :
    (inPassage «gabriel» = true ∧
     (words.drop 0).take 6 = ["ואקדיח", "מבחוץ", "ואעשה", "נס", "בתוך", "נס"]) ∧
    (miracles true true = 2 ∧ miracles true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (inside outside : Nat) :
    (inPassage «gabriel» = true ∧
     (words.drop 10).take 6 = ["באותה", "שעה", "פתח", "גבריאל", "ואמר", "ואמת"]) ∧
    (inside = 1 → outside = 1 → inside + outside = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MiracleWithinAMiracle
