import VerifiedTalmud.Catalog
/-! 43a:1. Moses sent a thousand from each tribe, and Pinehas with them; the Gemara reads “them” as the Sanhedrin. The model gives the number per tribe and asks whether Pinehas went with the holy vessels. Pinehas is the priest anointed for war, and the holy vessels are the Ark and the Tablets in it. The flag marks the Ark. -/
namespace Talmud.PinehasAnointedForWarAndTheArk
open Catalog

def words : List String := ["מונחין", "בארון", "וכן", "הוא", "אומר", "(במדבר", "לא,", "ו)", "וישלח", "אותם", "משה", "אלף", "למטה", "לצבא", "אותם", "ואת", "פינחס", "אותם", "אלו", "סנהדרין", "פינחס", "זה", "משוח", "מלחמה", "וכלי", "הקודש", "זה", "ארון", "ולוחות", "שבו", "וחצוצרות", "התרועה", "אלו", "השופרות"]

abbrev sentWith (p : Person) (ark : Bool) : Bool := decide (p = «pinchas») && ark
abbrev perTribe : Nat := 1000

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 10).take 1 = ["משה"]) else
  if p = «pinchas» then decide ((words.drop 16).take 1 = ["פינחס"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 8).take 6 = ["וישלח", "אותם", "משה", "אלף", "למטה", "לצבא"]) ∧
    (perTribe * 12 = 12000 ∧ sentWith «pinchas» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 20).take 10 = ["פינחס", "זה", "משוח", "מלחמה", "וכלי", "הקודש", "זה", "ארון", "ולוחות", "שבו"]) ∧
    (sentWith «pinchas» true = true ∧ sentWith «moses» a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PinehasAnointedForWarAndTheArk
