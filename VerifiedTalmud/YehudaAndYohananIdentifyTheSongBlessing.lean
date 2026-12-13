import VerifiedTalmud.Catalog
/-! 118a:1. Both recorded openings are three words long. The lengths coincide although the first words differ. Restricting attention to the two answers before the separate teaching that names Tarfon, the last word suffices to identify Yohanan. -/
namespace Talmud.YehudaAndYohananIdentifyTheSongBlessing
open Catalog

def words : List String := ["מאי", "ברכת", "השיר", "רב", "יהודה", "אמר", "יהללוך", "ה'", "אלהינו", "ורבי", "יוחנן", "אמר", "נשמת", "כל", "חי", "ת\"ר", "רביעי", "גומר", "עליו", "את", "ההלל", "ואומר", "הלל", "הגדול", "דברי", "ר\"ט", "וי\"א", "(תהלים", "כג,", "א)", "ה'", "רועי", "לא", "אחסר"]

def opening (p : Person) := if p = «rav-yehudah-b-yechezkel» then (words.drop 6).take 3 else if p = «rabbi-yochanan-b-napacha» then (words.drop 12).take 3 else []

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 25).take 1 = ["ר\"ט"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 3 = ["מאי", "ברכת", "השיר"] ∧
     (words.drop 6).take 3 = ["יהללוך", "ה'", "אלהינו"] ∧
     (words.drop 12).take 3 = ["נשמת", "כל", "חי"]) ∧
    ((opening «rav-yehudah-b-yechezkel»).length = 3 ∧ (opening «rabbi-yochanan-b-napacha»).length = 3 ∧ (opening «rav-yehudah-b-yechezkel»).head? ≠ (opening «rabbi-yochanan-b-napacha»).head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 9).take 6 = ["ורבי", "יוחנן", "אמר", "נשמת", "כל", "חי"] ∧
     (words.drop 21).take 5 = ["ואומר", "הלל", "הגדול", "דברי", "ר\"ט"]) ∧
    (p = «rav-yehudah-b-yechezkel» ∨ p = «rabbi-yochanan-b-napacha» → ((opening p).getLast? = ((words.drop 14).take 1).head? ↔ p = «rabbi-yochanan-b-napacha»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.YehudaAndYohananIdentifyTheSongBlessing
