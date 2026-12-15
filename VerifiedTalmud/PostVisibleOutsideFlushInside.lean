import VerifiedTalmud.Catalog
/-! 9b:3. Rabban Shimon ben Gamliel, the tanna of the baraita on side posts, taken to be Rabban Shimon ben Gamliel II. The first flag marks a post visible from outside, the second one flush with the wall inside. A post visible from outside and level inside counts as a side post by his view. -/
namespace Talmud.PostVisibleOutsideFlushInside
open Catalog

def words : List String := ["ולרבן", "שמעון", "בן", "גמליאל", "להוי", "כנראה", "מבחוץ", "ושוה", "מבפנים"]

abbrev permitsAlley (seenOutside flushInside : Bool) : Bool := seenOutside && flushInside

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["ולרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 4 = ["ולרבן", "שמעון", "בן", "גמליאל"]) ∧
    (permitsAlley true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 5 = ["להוי", "כנראה", "מבחוץ", "ושוה", "מבפנים"]) ∧
    (permitsAlley s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PostVisibleOutsideFlushInside
