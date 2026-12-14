import VerifiedTalmud.Catalog
/-! 28b:4. The flags mark the added time of fasting and that one fasted. The Torah excluded the addition from punishment and warning. Since punishment and warning were excluded for the addition, one might think women are not obligated at all; the verse teaches that they are. -/
namespace Talmud.AdditionToTheFastForWomen
open Catalog

def words : List String := ["יום", "הכפורים", "מדרב", "יהודה", "אמר", "רב", "נפקא", "לא", "נצרכא", "אלא", "לתוספת", "עינוי", "סד\"א", "הואיל", "ומיעט", "רחמנא", "לתוספת", "עינוי", "מעונש", "ומאזהרה", "לא", "נתחייבו", "נשים", "כלל", "קמ\"ל:"]

abbrev punished (isAddition fasted : Bool) : Bool := !isAddition && !fasted
abbrev womenObligated (punishmentExcluded taught : Bool) : Bool := taught || !punishmentExcluded

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["מדרב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["לא", "נצרכא", "אלא", "לתוספת", "עינוי"]) ∧
    (punished true f = false ∧ punished false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 4 = ["לא", "נתחייבו", "נשים", "כלל"]) ∧
    (womenObligated true false = false ∧ womenObligated true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdditionToTheFastForWomen
