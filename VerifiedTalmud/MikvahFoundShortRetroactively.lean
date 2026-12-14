import VerifiedTalmud.Catalog
/-! 31b:4–5. A mishna: a ritual bath measured and found short renders impure every purity done with it retroactively, private or public domain. The speaker is the Amora Rabbi Elazar ben Pedat; the mishna’s Rabbi Elazar is left unnamed. One might think “retroactively” means only twenty-four hours; it teaches that it reaches back to the last measurement. The flag marks the twenty-four-hour reading. -/
namespace Talmud.MikvahFoundShortRetroactively
open Catalog

def paragraph4 : List String := ["דברי", "ר'", "אלעזר:", "אמר", "ר'", "אלעזר", "חלוקין", "עליו", "חביריו", "על", "רבי", "אלעזר", "דתנן", "מקוה", "שנמדד", "ונמצא", "חסר", "כל", "טהרות", "שנעשו", "על", "גביו", "למפרע", "בין", "ברשות", "היחיד", "בין", "ברה\"ר", "טמאות"]
def paragraph5 : List String := ["פשיטא", "דחלוקין", "מהו", "דתימא", "מאי", "למפרע", "מעת", "לעת", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev impure (mikvahShort madeSinceMeasure : Bool) : Bool := mikvahShort && madeSinceMeasure
abbrev window (dayOnly : Bool) (hoursSinceMeasure : Nat) : Nat := if dayOnly then min 24 hoursSinceMeasure else hoursSinceMeasure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 10 = ["מקוה", "שנמדד", "ונמצא", "חסר", "כל", "טהרות", "שנעשו", "על", "גביו", "למפרע"]) ∧
    (impure true m = m ∧ impure false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 7 = ["מהו", "דתימא", "מאי", "למפרע", "מעת", "לעת", "קמ\"ל:"]) ∧
    (window false 100 = 100 ∧ window true 100 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MikvahFoundShortRetroactively
