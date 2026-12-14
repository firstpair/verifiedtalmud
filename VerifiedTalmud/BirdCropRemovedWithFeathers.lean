import VerifiedTalmud.Catalog
/-! 65a:21. The flags mark the word of the verse and its reading as “its feathers”: the crop is removed together with its feathers. The flags mark a knife and a cut around the crop. The priest cuts it out with a knife like a window. -/
namespace Talmud.BirdCropRemovedWithFeathers
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא", "בנוצתה", "בנוצה", "שלה", "קודרה", "בסכין", "כמין", "ארובה:"]

abbrev withFeathers (benotzatah readAsFeathers : Bool) := benotzatah && readAsFeathers
abbrev cutLikeWindow (knife aroundCrop : Bool) := knife && aroundCrop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["בנוצתה", "בנוצה", "שלה"]) ∧
    (withFeathers true true = true ∧ withFeathers b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 3 = ["קודרה", "בסכין", "כמין"]) ∧
    (cutLikeWindow true true = true ∧ cutLikeWindow false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BirdCropRemovedWithFeathers
