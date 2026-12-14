import VerifiedTalmud.Catalog
/-! 69b:1–2. He knows the oath is forbidden. His liability then turns on his not knowing that an offering is due. For Munbaz ignorance of the offering counts everywhere, so the teaching would add nothing. For the Rabbis it counts where the offering is a novelty, as with this oath, which is what Abaye denied. -/
namespace Talmud.IgnoranceOfTheOffering
open Catalog

def paragraph1 : List String := ["קמ\"ל", "מיתיבי", "איזהו", "שגגת", "שבועת", "ביטוי", "לשעבר", "שאם", "אמר", "יודע", "אני", "ששבועה", "זו", "אסורה", "אבל", "איני", "יודע", "אם", "חייבין", "עליה", "קרבן", "או", "לא", "חייב", "הא", "מני", "מונבז", "היא"]
def paragraph2 : List String := ["(לישנא", "אחרינא", "מני", "אילימא", "מונבז", "פשיטא", "השתא", "בכל", "התורה", "דלאו", "חידוש", "הוא", "אמר", "שגגת", "קרבן", "שמה", "שגגה", "הכא", "דחידוש", "הוא", "לא", "כ\"ש", "אלא", "לאו", "רבנן", "היא", "ותיובתא", "דאביי", "תיובתא):"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableForOath (knowsForbidden knowsOffering : Bool) := knowsForbidden && !knowsOffering
abbrev offeringIgnoranceCounts (munbazView novelOffering : Bool) := munbazView || novelOffering

def inPassage (p : Person) : Bool :=
  if p = «munbaz» then decide ((words.drop 26).take 2 = ["מונבז", "היא"]) else
  if p = «abaye» then decide ((words.drop 55).take 1 = ["דאביי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 10 = ["אבל", "איני", "יודע", "אם", "חייבין", "עליה", "קרבן", "או", "לא", "חייב"]) ∧
    (liableForOath true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (n : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 5 = ["אלא", "לאו", "רבנן", "היא", "ותיובתא"]) ∧
    (offeringIgnoranceCounts true n = true ∧ (offeringIgnoranceCounts false n = true ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.IgnoranceOfTheOffering
