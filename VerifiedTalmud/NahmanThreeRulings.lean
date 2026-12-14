import VerifiedTalmud.Catalog
/-! 68b:14. A true value marks an authority whose view Rav Naḥman adopts in this statement. Rav Naḥman himself is the one ruling, not one of the three. -/
namespace Talmud.NahmanThreeRulings
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "הלכה", "כרבי", "יהודה", "והלכה", "כרבי", "יוסי", "ברבי", "יהודה", "והלכה", "כרבן", "שמעון", "בן", "גמליאל"]

abbrev followed (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai») || decide (p = «rabbi-yose-b-yehudah») || decide (p = «rabban-shimon-b-gamliel-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 8).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 8 = ["הלכה", "כרבי", "יהודה", "והלכה", "כרבי", "יוסי", "ברבי", "יהודה"]) ∧
    (followed «rabbi-yehudah-b-ilai» = true ∧ followed «rabbi-yose-b-yehudah» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 5 = ["והלכה", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    (followed «rabban-shimon-b-gamliel-(ii)» = true ∧ followed «rav-nachman-b-yaakov» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanThreeRulings
