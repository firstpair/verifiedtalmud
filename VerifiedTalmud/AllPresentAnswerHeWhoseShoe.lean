import VerifiedTalmud.Catalog
/-! 106b:13. The judges, not the students. The first flag says the person is a judge, the second that Rabbi Yehuda’s view, that all present must say it, is followed. He told all present to answer “he whose shoe was removed”, and the words appear three times in his instruction, one count each. -/
namespace Talmud.AllPresentAnswerHeWhoseShoe
open Catalog

def words : List String := ["ונקרא", "שמו", "בישראל", "בית", "חלוץ", "הנעל", "מצוה", "בדיינין", "ולא", "בתלמידים:", "תניא", "א\"ר", "יהודה", "פעם", "אחת", "היינו", "יושבים", "לפני", "רבי", "טרפון", "ובאתה", "יבמה", "לחלוץ", "ואמר", "לנו", "ענו", "כולכם", "חלוץ", "הנעל", "חלוץ", "הנעל", "חלוץ", "הנעל:"]

abbrev mustRecite (judge yehudaView : Bool) : Bool := judge || yehudaView
abbrev recitations (a b c : Nat) : Nat := a + b + c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 17).take 3 = ["לפני", "רבי", "טרפון"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 6).take 4 = ["מצוה", "בדיינין", "ולא", "בתלמידים:"]) ∧
    (mustRecite true y = true ∧ mustRecite false false = false ∧ mustRecite false true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 25).take 8 = ["ענו", "כולכם", "חלוץ", "הנעל", "חלוץ", "הנעל", "חלוץ", "הנעל:"]) ∧
    (a = 1 → b = 1 → c = 1 → recitations a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold recitations
  omega

end Talmud.AllPresentAnswerHeWhoseShoe
