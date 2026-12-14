import VerifiedTalmud.Catalog
/-! 58b:12–13. The first flag records that she is called the slave’s girl, Rav Naḥman’s mark of the start; the second that she goes in the market with her hair uncovered, Rav Huna’s mark of her release. Before she is called his girl she is not yet designated; once she uncovers her hair in the market she is released. -/
namespace Talmud.MaidservantDesignatedForASlave
open Catalog

def paragraph12 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "ר'", "אלעזר", "אמר", "ר'", "חנינא", "בן", "נח", "שייחד", "שפחה", "לעבדו", "ובא", "עליה", "נהרג", "עליה"]
def paragraph13 : List String := ["מאימת", "אמר", "רב", "נחמן", "מדקראו", "לה", "רביתא", "דפלניא", "מאימת", "התרתה", "אמר", "רב", "הונא", "משפרעה", "ראשה", "בשוק"]

def words : List String := paragraph12 ++ paragraph13
abbrev designated (calledHisGirl hairUncovered : Bool) := calledHisGirl && !hairUncovered

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["אלעזר", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 3 = ["חנינא", "בן", "נח"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 29).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 12).take 7 = ["שייחד", "שפחה", "לעבדו", "ובא", "עליה", "נהרג", "עליה"]) ∧
    (designated true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 32).take 3 = ["משפרעה", "ראשה", "בשוק"]) ∧
    (designated false false = false ∧ designated true true = false ∧ designated true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidservantDesignatedForASlave
