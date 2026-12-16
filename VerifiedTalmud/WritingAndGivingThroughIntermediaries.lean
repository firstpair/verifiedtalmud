import VerifiedTalmud.Catalog
/-! 71b:9–10. In the first case, actual delivery is given. Without a mandate to give, both scribe and witnesses need the husband’s own direction. The Gemara initially identifies the inferred delegation of verbal directions with Rabbi Meir. This models that inference. -/
namespace Talmud.WritingAndGivingThroughIntermediaries
open Catalog

def paragraph9 : List String := ["מתני׳", "אמרו", "לו", "נכתוב", "גט", "לאשתך", "ואמר", "להן", "כתובו", "אמרו", "לסופר", "וכתב", "ולעדים", "וחתמו", "אע\"פ", "שכתבוהו", "וחתמוהו", "ונתנוהו", "לו", "וחזר", "ונתנו", "לה", "הרי", "הגט", "בטל", "עד", "שיאמר", "לסופר", "כתוב", "ולעדים", "חתומו:"]
def paragraph10 : List String := ["גמ׳", "טעמא", "דלא", "אמר", "תנו", "הא", "אמר", "תנו", "נותנין", "מני", "ר\"מ", "היא", "דאמר", "מילי", "מימסרן", "לשליח"]

def words : List String := paragraph9 ++ paragraph10
abbrev authority240 (scribe witnesses give delegation : Bool) := (scribe && witnesses) || (give && delegation)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 41).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (s w d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["אמרו", "לסופר", "וכתב", "ולעדים", "וחתמו"] ∧
     (words.drop 22).take 9 = ["הרי", "הגט", "בטל", "עד", "שיאמר", "לסופר", "כתוב", "ולעדים", "חתומו:"]) ∧
    (authority240 s w false d = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 11 = ["הא", "אמר", "תנו", "נותנין", "מני", "ר\"מ", "היא", "דאמר", "מילי", "מימסרן", "לשליח"]) ∧
    (authority240 false false true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WritingAndGivingThroughIntermediaries
