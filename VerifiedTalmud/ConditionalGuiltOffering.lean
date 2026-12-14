import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:5–6. Rav Reḥumi’s proposal in the name of Rav Huna bar Taḥlifa depends on Rabbi Eliezer’s view. The inference is rejected in the reply that follows, which says the speaker confused two kinds of offering. The record keeps only the two tannaitic positions. -/
namespace Talmud.ConditionalGuiltOffering
open Catalog

def paragraph5 : List String := ["יתיב", "רב", "רחומי", "קמיה", "דרבינא", "ויתיב", "וקאמר", "משמיה", "דרב", "הונא", "בר", "תחליפא", "ונימא", "אשם", "זה", "יהא", "אשם", "תלוי"]
def paragraph6 : List String := ["ש\"מ", "מאן", "תנא", "דפליג", "עליה", "דר'", "אליעזר", "רבי", "שמעון", "הוא", "דאמר", "אין", "מתנדבין", "אשם", "תלוי", "אמר", "ליה", "תורה", "תורה", "אימרי", "בדיכרי", "מיחלפי", "לך:"]

def words : List String := paragraph5 ++ paragraph6
abbrev allowsVoluntary (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rav-rechumi» then decide ((words.drop 2).take 1 = ["רחומי"]) else
  if p = «rav-huna-b-tahlifa» then decide ((words.drop 9).take 3 = ["הונא", "בר", "תחליפא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["אליעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-rechumi» = true ∧
     inPassage «rav-huna-b-tahlifa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["ונימא", "אשם", "זה", "יהא", "אשם", "תלוי"]) ∧
    (allowsVoluntary «rabbi-eliezer-b-hyrcanus» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-rechumi» = true ∧
     inPassage «rav-huna-b-tahlifa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 8 = ["רבי", "שמעון", "הוא", "דאמר", "אין", "מתנדבין", "אשם", "תלוי"]) ∧
    (allowsVoluntary «shimon-bar-yochai» = false ∧ allowsVoluntary «rabbi-eliezer-b-hyrcanus» ≠ allowsVoluntary «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalGuiltOffering
