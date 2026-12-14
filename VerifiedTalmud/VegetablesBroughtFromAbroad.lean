import VerifiedTalmud.Catalog
/-! 53b:2. The first flag chooses Rabbi Ḥananya ben Gamliel’s view, the second that the vegetables come from abroad. He permits it; the first tanna forbids it. Rabbi Yirmeya explains: because of the clod of foreign earth that comes with them. Local vegetables are not affected. -/
namespace Talmud.VegetablesBroughtFromAbroad
open Catalog

def words : List String := ["כתנאי", "אין", "מביאין", "ירק", "מן", "חוצה", "לארץ", "לארץ", "רבי", "חנניה", "בן", "גמליאל", "אומר", "מביאין", "ירק", "מחוצה", "לארץ", "לארץ", "מ\"ט", "דמאן", "דאמר", "אין", "מביאין", "אמר", "רבי", "ירמיה", "משום", "גוש:"]

abbrev mayBring (hananyaView fromAbroad : Bool) := !fromAbroad || hananyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananiah-b-gamaliel» then decide ((words.drop 8).take 5 = ["רבי", "חנניה", "בן", "גמליאל", "אומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 4 = ["אמר", "רבי", "ירמיה", "משום"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hananiah-b-gamaliel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 8).take 6 = ["רבי", "חנניה", "בן", "גמליאל", "אומר", "מביאין"]) ∧
    (mayBring h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-hananiah-b-gamaliel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 23).take 4 = ["אמר", "רבי", "ירמיה", "משום"]) ∧
    (mayBring false true = false ∧ mayBring false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetablesBroughtFromAbroad
