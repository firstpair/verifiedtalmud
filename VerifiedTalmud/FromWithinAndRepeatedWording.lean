import VerifiedTalmud.Catalog
/-! 94a:17. The objection to the account of Rabbi Eliezer about the edges of the public domain treats the wording as independently chosen. Without borrowing, the model permits the phrase precisely for the literal referent. Add the possibility that Rabbi Eliezer mirrors the Rabbis’ wording. The two proposed referents now give an identical phrase just when this borrowing is enabled. -/
namespace Talmud.FromWithinAndRepeatedWording
open Catalog

def words : List String := ["והא", "מתוכה", "קאמר"]
def context94ap15 : List String := ["ואיבעית", "אימא", "בצידי", "רשות", "הרבים", "קמיפלגי", "דרבי", "אליעזר", "סבר", "צידי", "רשות", "הרבים", "כרשות", "הרבים", "דמו", "ורבנן", "סברי", "צידי", "רשות", "הרבים", "לאו", "כרשות", "הרבים", "דמו"]
def context94ap18 : List String := ["איידי", "דאמור", "רבנן", "מתוכה", "אמר", "איהו", "נמי", "מתוכה"]


def saysWithin (literal echo : Bool) := literal || echo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context94ap15.drop 7).take 2 = ["אליעזר", "סבר"]) else
  false

theorem objection (literal : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context94ap15.drop 2).take 4 = ["בצידי", "רשות", "הרבים", "קמיפלגי"] ∧
     (words.drop 0).take 3 = ["והא", "מתוכה", "קאמר"]) ∧
    (saysWithin literal false = true ↔ literal = true) := by
  refine ⟨by decide, ?_⟩
  cases literal <;> decide

theorem reply (echo : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context94ap18.drop 0).take 8 = ["איידי", "דאמור", "רבנן", "מתוכה", "אמר", "איהו", "נמי", "מתוכה"] ∧
     (words.drop 1).take 2 = ["מתוכה", "קאמר"]) ∧
    (saysWithin true echo = saysWithin false echo ↔ echo = true) := by
  refine ⟨by decide, ?_⟩
  cases echo <;> decide

end Talmud.FromWithinAndRepeatedWording
