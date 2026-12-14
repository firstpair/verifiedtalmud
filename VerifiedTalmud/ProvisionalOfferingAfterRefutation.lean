import VerifiedTalmud.Catalog
/-! 24a:3–5. Rav’s statement concerns an offering set aside on the word of witnesses who were then shown to be conspiring. The tanna to whom they concede is abbreviated and not linked. In Rava’s objection a later pair of two has no more weight than the earlier pair of two. -/
namespace Talmud.ProvisionalOfferingAfterRefutation
open Catalog

def paragraph3 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מודים", "חכמים", "לר\"מ", "באשם", "תלוי", "שהוזמו", "עדיו", "דיצא", "וירעה", "בעדר"]
def paragraph4 : List String := ["מ\"ט", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "אלא", "היכא", "דאפרשיה", "ע\"פ", "עצמו", "ואמרינן", "לבו", "נוקפו", "אבל", "היכא", "דע\"פ", "עדים", "אפרשיה", "לא", "הוה", "סמוך", "עילוי", "דעדים", "דסבר", "דלמא", "אתו", "אחרים", "ומזמי", "להו"]
def paragraph5 : List String := ["מתיב", "רבא", "שור", "הנסקל", "אינו", "כן", "אם", "עד", "שלא", "נסקל", "יצא", "וירעה", "בעדר", "ה\"ד", "אילימא", "דאתו", "בי", "תרי", "אמרי", "הרג", "ובי", "תרי", "אמרי", "לא", "הרג", "מאי", "חזית", "דציית", "לבתראי", "ציית", "להו", "לקמאי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev grazes (designatedByWitnesses refuted : Bool) := designatedByWitnesses && refuted
abbrev outweighs (later earlier : Nat) := decide (later > earlier)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מודים"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["באשם", "תלוי", "שהוזמו", "עדיו", "דיצא", "וירעה", "בעדר"] ∧
     (words.drop 33).take 7 = ["עדים", "אפרשיה", "לא", "הוה", "סמוך", "עילוי", "דעדים"]) ∧
    (grazes w r = true ↔ (w = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 71).take 7 = ["מאי", "חזית", "דציית", "לבתראי", "ציית", "להו", "לקמאי"]) ∧
    (outweighs 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProvisionalOfferingAfterRefutation
