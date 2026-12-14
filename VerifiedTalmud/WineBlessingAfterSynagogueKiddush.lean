import VerifiedTalmud.Catalog
/-! 101a:10. They have fulfilled even the blessing over wine for the meal at home. The flags are his view and that they moved to another place; on the contrary view a move requires a new blessing. Yes: Rabbi Ḥanin bar Abaye (not in the catalog) reports in Rabbi Pedat’s name that Rabbi Yoḥanan needs no new blessing on a change of wine either; his list continues after this paragraph. -/
namespace Talmud.WineBlessingAfterSynagogueKiddush
open Catalog

def words : List String := ["ור'", "יוחנן", "אמר", "אף", "ידי", "יין", "נמי", "יצאו", "ואזדא", "ר'", "יוחנן", "לטעמיה", "דא\"ר", "חנין", "בר", "אביי", "א\"ר", "פדת", "אמר", "ר'", "יוחנן", "אחד", "שינוי", "יין"]

abbrev wineFulfilled (yochanan movedPlace : Bool) : Bool := yochanan || !movedPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["ור'", "יוחנן", "אמר", "אף"]) else
  if p = «rabbi-pedat» then decide ((words.drop 17).take 2 = ["פדת", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 3).take 5 = ["אף", "ידי", "יין", "נמי", "יצאו"]) ∧
    (wineFulfilled true true = true ∧ wineFulfilled false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 8).take 4 = ["ואזדא", "ר'", "יוחנן", "לטעמיה"]) ∧
    (wineFulfilled true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WineBlessingAfterSynagogueKiddush
