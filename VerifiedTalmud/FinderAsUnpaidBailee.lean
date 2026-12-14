import VerifiedTalmud.Catalog
/-! 44a:6. The first flag marks an unpaid bailee, the second negligence. A paid bailee is liable even without negligence, an unpaid one only for negligence. The flags mark an unpaid bailee and negligence. Rabbah treats the finder as an unpaid bailee, liable only for negligence. -/
namespace Talmud.FinderAsUnpaidBailee
open Catalog

def words : List String := ["ובשומר", "אבדה", "קמיפלגי", "דאיתמר", "שומר", "אבדה", "רבה", "אמר", "כשומר", "חנם"]

abbrev liableForLoss (unpaid negligent : Bool) := negligent || !unpaid

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 2 = ["רבה", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 2 = ["שומר", "אבדה"]) ∧
    (liableForLoss false n = true ∧ liableForLoss true false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 2 = ["כשומר", "חנם"]) ∧
    (liableForLoss true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FinderAsUnpaidBailee
