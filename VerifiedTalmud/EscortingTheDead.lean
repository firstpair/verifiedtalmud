import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:12. The flags record seeing the dead and escorting the dead. The paragraph goes on to the reward of one who escorts. -/
namespace Talmud.EscortingTheDead
open Catalog

def words : List String := ["אמר", "רחבה", "אמר", "רב", "יהודה", "כל", "הרואה", "המת", "ואינו", "מלוהו", "עובר", "משום", "לועג", "לרש", "חרף", "עושהו", "ואם", "הלוהו", "מה", "שכרו", "אמר", "רב", "אסי", "עליו", "הכתוב", "אומר", "(משלי", "יט,", "יז)", "מלוה", "ה'", "חונן", "דל", "(משלי", "יד,", "לא)", "ומכבדו", "חונן", "אביון:"]

abbrev transgresses (sees escorts : Bool) := sees && !escorts

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 1).take 1 = ["רחבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-asi-berakhot-18a» then decide ((words.drop 21).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (s e : Bool) :
    (participant «rav-asi-berakhot-18a» = true) ∧
    ((inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 11 = ["כל", "הרואה", "המת", "ואינו", "מלוהו", "עובר", "משום", "לועג", "לרש", "חרף", "עושהו"]) ∧
    (transgresses s e = true ↔ s = true ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (s : Bool) :
    (participant «rav-asi-berakhot-18a» = true) ∧
    ((inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 4 = ["ואם", "הלוהו", "מה", "שכרו"]) ∧
    (transgresses s true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EscortingTheDead
