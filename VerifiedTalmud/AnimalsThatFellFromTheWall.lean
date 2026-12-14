import VerifiedTalmud.Catalog
/-! 21b:10–11. The first flag marks a jump rather than a fall; the second marks negligence at the outset. A shaky wall makes the start negligent. -/
namespace Talmud.AnimalsThatFellFromTheWall
open Catalog

def paragraph10 : List String := ["כגון", "דמקרבי", "כלים", "לגבי", "כותל", "דכי", "קפצי", "בקפיצה", "לא", "נפלי", "עלייהו", "ואפילו", "תחלתו", "בפשיעה", "ליכא"]
def paragraph11 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "פעמים", "שאפילו", "נפלו", "נמי", "חייב", "משכחת", "לה", "בכותל", "רעוע", "מאי", "ניהו", "דאבעי", "ליה", "לאסוקי", "דעתא", "דנפיל", "ארחי", "סוף", "סוף", "לא", "נפל", "ארחי", "ונפול", "אינהו", "תחלתו", "בפשיעה", "וסופו", "באונס", "הוא", "לא", "צריכא", "בכותל", "צר"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableForFall (jumped negligentStart : Bool) : Bool := jumped || negligentStart

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 17).take 1 = ["זביד"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["דרבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["ואפילו", "תחלתו", "בפשיעה", "ליכא"]) ∧
    (liableForFall false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 9 = ["פעמים", "שאפילו", "נפלו", "נמי", "חייב", "משכחת", "לה", "בכותל", "רעוע"]) ∧
    (liableForFall j true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.AnimalsThatFellFromTheWall
