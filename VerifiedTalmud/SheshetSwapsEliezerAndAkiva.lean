import VerifiedTalmud.Catalog
/-! 19a:3. Only the meaning of the verses they expound; Rav Sheshet says the same. The flags mark each one’s statement. He swaps the opinions of Rabbi Eliezer and Rabbi Akiva; the flags mark the view as attributed in the mishna to each. -/
namespace Talmud.SheshetSwapsEliezerAndAkiva
open Catalog

def words : List String := ["ורבי", "יוחנן", "אמר", "משמעות", "דורשין", "איכא", "בינייהו", "וכן", "אמר", "רב", "ששת", "משמעות", "דורשין", "איכא", "בינייהו", "דרב", "ששת", "מחליף", "דרבי", "אליעזר", "לרבי", "עקיבא", "ודרבי", "עקיבא", "לרבי", "אליעזר"]

abbrev differInExegesis (yochanan sheshet : Bool) := yochanan && sheshet
abbrev swapped (eliezerView akivaView : Bool) := akivaView && !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 3 = ["רב", "ששת", "משמעות"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 3 = ["דרבי", "אליעזר", "לרבי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 2 = ["עקיבא", "ודרבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["משמעות", "דורשין", "איכא", "בינייהו"]) ∧
    (differInExegesis true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 7 = ["דרב", "ששת", "מחליף", "דרבי", "אליעזר", "לרבי", "עקיבא"]) ∧
    (swapped e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SheshetSwapsEliezerAndAkiva
