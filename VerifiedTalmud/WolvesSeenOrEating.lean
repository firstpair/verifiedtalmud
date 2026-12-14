import VerifiedTalmud.Catalog
/-! 19a:4. The flags record wolves being seen and wolves devouring children. Read the first account as requiring an attack by wolves that appeared. The accounts part only for a sighting without an attack. -/
namespace Talmud.WolvesSeenOrEating
open Catalog

def words : List String := ["מעשה", "שירדו", "זקנים", "מירושלים", "לעריהם", "וגזרו", "תענית", "על", "שנראה", "כמלא", "פי", "תנור", "שדפון", "באשקלון", "ועוד", "גזרו", "תענית", "על", "שאכלו", "זאבים", "שני", "תינוקות", "בעבר", "הירדן", "רבי", "יוסי", "אומר", "לא", "על", "שאכלו", "אלא", "על", "שנראו:"]

abbrev firstView (seen ate : Bool) := seen && ate
abbrev yoseView (seen _ate : Bool) := seen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 1 = ["יוסי"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 6 = ["לא", "על", "שאכלו", "אלא", "על", "שנראו:"]) ∧
    (yoseView s a = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 7 = ["על", "שאכלו", "זאבים", "שני", "תינוקות", "בעבר", "הירדן"]) ∧
    (firstView s a ≠ yoseView s a ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.WolvesSeenOrEating
