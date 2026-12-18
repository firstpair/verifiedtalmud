import VerifiedTalmud.Catalog
/-! 41a:20. After judgment, track only what this phrase adds concerning eating and benefit. False in the second argument denotes slaughter before stoning. The objection applies the phrase to benefit after stoning, where the prohibition of eating is independently known. This is a proposed alternative. -/
namespace Talmud.TwoReadingsOfTheProhibitionOnTheOx
open Catalog

def words : List String := ["וממאי", "דלא", "יאכל", "את", "בשרו", "להיכא", "דשחטו", "אחר", "שנגמר", "דינו", "שאסור", "באכילה", "אימא", "דהיכא", "דשחטו", "לאחר", "שנגמר", "דינו", "שרי", "באכילה", "הוא", "והאי", "לא", "יאכל", "את", "בשרו", "להיכא", "דסקליה", "מסקל", "דאסור", "בהנאה", "הוא", "כדר'", "אבהו"]

abbrev extra1553 (alternative alreadyStoned : Bool) := if alternative then (false,alreadyStoned) else (!alreadyStoned,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 32).take 2 = ["כדר'", "אבהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 6 = ["דשחטו", "אחר", "שנגמר", "דינו", "שאסור", "באכילה"] ∧
     (words.drop 14).take 6 = ["דשחטו", "לאחר", "שנגמר", "דינו", "שרי", "באכילה"]) ∧
    ((extra1553 a false).1 = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 8 = ["להיכא", "דסקליה", "מסקל", "דאסור", "בהנאה", "הוא", "כדר'", "אבהו"]) ∧
    ((extra1553 a s).2 = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.TwoReadingsOfTheProhibitionOnTheOx
