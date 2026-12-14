import VerifiedTalmud.Catalog
/-! 21b:9–10. The flags mark a domestic animal and a wild animal or bird. The mishna applies those prohibitions to wild animals and birds as well as domestic ones. The flags mark sheep’s wool and linen. A bird’s down mixed with linen carries no liability for diverse kinds; only wool with linen does. -/
namespace Talmud.FeathersAreNotWool
open Catalog

def paragraph9 : List String := ["כלאים", "דמאי", "אילימא", "כלאים", "דהרבעה", "וכלאים", "דחרישה", "והתנן", "חיה", "ועוף", "כיוצא", "בהן"]
def paragraph10 : List String := ["אלא", "אמר", "אביי", "שצימרו", "אין", "חייבין", "עליו", "משום", "כלאים"]

def words : List String := paragraph9 ++ paragraph10
abbrev kilayimApply (domestic wildOrBird : Bool) := domestic || wildOrBird
abbrev shaatnez (sheepWool linen : Bool) := sheepWool && linen

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 13).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 5 = ["והתנן", "חיה", "ועוף", "כיוצא", "בהן"]) ∧
    (kilayimApply d true = true ∧ kilayimApply true w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 6 = ["שצימרו", "אין", "חייבין", "עליו", "משום", "כלאים"]) ∧
    (shaatnez false true = false ∧ shaatnez true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeathersAreNotWool
