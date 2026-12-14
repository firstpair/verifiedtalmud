import VerifiedTalmud.Catalog
/-! 16b:18. The flags mark that the psalm says Cush and that the man’s name is Saul. Cush is an epithet for Saul. The flags mark that a man stands out and that he stands out in his deeds. As a Cushite stands out by his skin, Saul stood out by his deeds. -/
namespace Talmud.CushTheBenjaminite
open Catalog

def words : List String := ["היינו", "דכתיב", "(תהלים", "ז,", "א)", "שגיון", "לדוד", "אשר", "שר", "לה'", "על", "דברי", "כוש", "בן", "ימיני", "וכי", "כוש", "שמו", "והלא", "שאול", "שמו", "אלא", "מה", "כושי", "משונה", "בעורו", "אף", "שאול", "משונה", "במעשיו"]

abbrev epithet (calledCush namedSaul : Bool) : Bool := calledCush && namedSaul
abbrev likeCushite (distinctive inDeeds : Bool) : Bool := distinctive && inDeeds

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 5).take 3 = ["שגיון", "לדוד", "אשר"]) else
  if p = «king-saul» then decide ((words.drop 18).take 3 = ["והלא", "שאול", "שמו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 15).take 6 = ["וכי", "כוש", "שמו", "והלא", "שאול", "שמו"]) ∧
    (epithet true true = true ∧ epithet c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 26).take 4 = ["אף", "שאול", "משונה", "במעשיו"]) ∧
    (likeCushite true true = true ∧ likeCushite d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CushTheBenjaminite
