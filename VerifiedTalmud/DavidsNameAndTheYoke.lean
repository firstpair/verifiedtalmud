import VerifiedTalmud.Catalog
/-! 16b:21. In Rabbi Shmuel bar Naḥmani’s report from Rabbi Yonatan, the interpretation retains the four-word designation of David son of Jesse verbatim before replacing the ending. The reading changes the passive expression about being raised into a description of David raising the yoke of repentance. The two four-word endings have no word in common. -/
namespace Talmud.DavidsNameAndTheYoke
open Catalog

def words : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאי", "דכתיב", "(שמואל", "ב", "כג,", "א)", "נאם", "דוד", "בן", "ישי", "ונאם", "הגבר", "הוקם", "על", "נאם", "דוד", "בן", "ישי", "שהקים", "עולה", "של", "תשובה"]

def textAt (i n : Nat) := (words.drop i).take n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 1 = ["יונתן"]) else
  if p = «king-david» then decide ((words.drop 13).take 1 = ["דוד"]) else
  if p = «jesse» then decide ((words.drop 15).take 1 = ["ישי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     (words.drop 12).take 8 = ["נאם", "דוד", "בן", "ישי", "ונאם", "הגבר", "הוקם", "על"] ∧
     (words.drop 20).take 8 = ["נאם", "דוד", "בן", "ישי", "שהקים", "עולה", "של", "תשובה"]) ∧
    (textAt 12 4 = textAt 20 4 ∧ textAt 16 4 ≠ textAt 24 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     (words.drop 18).take 2 = ["הוקם", "על"] ∧
     (words.drop 24).take 4 = ["שהקים", "עולה", "של", "תשובה"]) ∧
    ((textAt 16 4).all (fun x => !(textAt 24 4).contains x) = true ∧ (textAt 24 4).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidsNameAndTheYoke
