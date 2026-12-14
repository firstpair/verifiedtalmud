import VerifiedTalmud.Catalog
/-! 78b:1. Since both the married and the betrothed woman are his wife, as the sale of the one is void so is the other. The first flag marks property that came to her when married, the second when betrothed. We are embarrassed about the new property, and you load the old upon us; so the sale of property she received when betrothed stands after the fact. Rabban Gamliel appears only in abbreviation and is left unnamed. -/
namespace Talmud.EmbarrassedByTheNewProperty
open Catalog

def words : List String := ["ת\"ש", "דתניא", "א\"ר", "יהודה", "אמרו", "לפני", "ר\"ג", "הואיל", "וזו", "אשתו", "וזו", "אשתו", "זו", "מכרה", "בטל", "אף", "זו", "מכרה", "בטל", "אמר", "להן", "על", "החדשים", "אנו", "בושים", "אלא", "שאתם", "מגלגלים", "עלינו", "את", "הישנים", "שמע", "מינה", "דיעבד", "קאמר", "שמע", "מינה"]

abbrev proposedVoid (married betrothed : Bool) : Bool := married || betrothed
abbrev gamlielVoids (married : Bool) : Bool := married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "אמרו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["הואיל", "וזו", "אשתו", "וזו", "אשתו"]) ∧
    (proposedVoid false true = true ∧ proposedVoid true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 4 = ["על", "החדשים", "אנו", "בושים"]) ∧
    (gamlielVoids true = true ∧ gamlielVoids false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EmbarrassedByTheNewProperty
