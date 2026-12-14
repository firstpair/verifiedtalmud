import VerifiedTalmud.Catalog
/-! 40b:4. Use three mutually exclusive instructions to the witnesses. An explicit instruction to hide meets both reports of Rav Yosef’s test. The broader report alone treats silence as secrecy. The proof exhausts all three possible directions to the witnesses. -/
namespace Talmud.JosephConcealedGiftSilence
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "האי", "מתנתא", "טמירתא", "לא", "מגבינן", "בה", "היכי", "דמי", "מתנתא", "טמירתא", "אמר", "רב", "יוסף", "דאמר", "להו", "לסהדי", "זילו", "אטמורו", "וכתבו", "ליה", "ואיכא", "דאמרי", "אמר", "רב", "יוסף", "דלא", "אמר", "להו", "תיתבו", "בשוקא", "ובבריתא", "ותכתבו", "ליה", "מאי", "בינייהו", "איכא", "בינייהו", "סתמא"]

inductive Direction where
  | hide | silent | publish
  deriving DecidableEq
def first (d : Direction) : Prop := d = .hide
def second (d : Direction) : Prop := d ≠ .publish

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 1 = ["יוסף"]) else
  false

theorem textualCase (d : Direction) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 8 = ["אמר", "רב", "יוסף", "דאמר", "להו", "לסהדי", "זילו", "אטמורו"] ∧
     (words.drop 28).take 6 = ["דלא", "אמר", "להו", "תיתבו", "בשוקא", "ובבריתא"]) ∧
    (first d → second d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [first, second]

theorem consequence (d : Direction) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 5 = ["מאי", "בינייהו", "איכא", "בינייהו", "סתמא"]) ∧
    ((second d ∧ ¬ first d) ↔ d = .silent) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [first, second]

end Talmud.JosephConcealedGiftSilence
