import VerifiedTalmud.Catalog
/-! 106b:10. The flag is Rabbi Yishmael’s view, the second that the money is the profit from produce. Use 0 is gold plating for the Holy of Holies, 1 the altar’s “summer” offerings, 2 service vessels. The first tanna plates the Holy of Holies. The leftover produce goes to the altar’s summer offerings and the leftover collection to service vessels. Rabbi Yishmael of the mishna is Rabbi Yishmael ben Elisha. -/
namespace Talmud.LeftoverShekelsForPlatingOrVessels
open Catalog

def words : List String := ["תנאי", "היא", "דתנן", "מותר", "תרומה", "מה", "היו", "עושין", "בה", "ריקועי", "זהב", "ציפוי", "לבית", "קדשי", "הקדשים", "ר'", "ישמעאל", "אומר", "מותר", "פירות", "לקיץ", "המזבח", "מותר", "תרומה", "לכלי", "שרת"]

abbrev use (yishmaelView fromProduce : Bool) : Nat := if yishmaelView then (if fromProduce then 1 else 2) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 6 = ["ריקועי", "זהב", "ציפוי", "לבית", "קדשי", "הקדשים"]) ∧
    (use false p = 0) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 4 = ["מותר", "תרומה", "לכלי", "שרת"]) ∧
    (use true true = 1 ∧ use true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftoverShekelsForPlatingOrVessels
