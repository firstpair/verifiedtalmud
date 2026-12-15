import VerifiedTalmud.Catalog
/-! 65a:5. He proposes the line about kings’ daughters in Psalms. The pair records chapter and verse in the indicated book. He chooses Isaiah on the unseen reward. Each proposed reply is assigned to its own speaker. -/
namespace Talmud.PappiAndNahmanOnTwoVersesOfReward
open Catalog

def words : List String := ["אמר", "רב", "פפי", "איבעי", "ליה", "למימרא", "ליה", "מהאי", "קרא", "(תהלים", "מה,", "י)", "בנות", "מלכים", "ביקרותיך", "נצבה", "שגל", "לימינך", "בכתם", "אופיר", "אמר", "ר\"נ", "בר", "יצחק", "איבעי", "ליה", "למימרא", "ליה", "מהכא", "(ישעיהו", "סד,", "ג)", "עין", "לא", "ראתה", "אלהים", "זולתך", "יעשה", "למחכה", "לו:"]

abbrev answer (p : Person) : Option (Nat × Nat) := if p = «rav-pappi» then some (45,10) else if p = «rav-nahman-b-yitzhak» then some (64,3) else none

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 1).take 2 = ["רב", "פפי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 21).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 3 = ["בנות", "מלכים", "ביקרותיך"]) ∧
    (answer «rav-pappi» = some (45,10)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 32).take 5 = ["עין", "לא", "ראתה", "אלהים", "זולתך"]) ∧
    (answer «rav-nahman-b-yitzhak» = some (64,3) ∧ answer «rav-nahman-b-yitzhak» ≠ answer «rav-pappi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappiAndNahmanOnTwoVersesOfReward
