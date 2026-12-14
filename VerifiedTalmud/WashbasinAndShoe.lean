import VerifiedTalmud.Catalog
/-! 105a:1. Number the washbasin clause 0 and the shoe clause 1. The angels ask what will happen when David arrives. The answer is that the parties will be made friends. -/
namespace Talmud.WashbasinAndShoe
open Catalog

def words : List String := ["דקאתי", "מיהודה", "מואב", "סיר", "רחצי", "זה", "גחזי", "שלקה", "על", "עסקי", "רחיצה", "על", "אדום", "אשליך", "נעלי", "זה", "דואג", "האדומי", "עלי", "פלשת", "התרועעי", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "אם", "יבא", "דוד", "שהרג", "את", "הפלשתי", "והוריש", "את", "בניך", "גת", "מה", "אתה", "עושה", "לו", "אמר", "להן", "עלי", "לעשותן", "ריעים", "זה", "לזה"]

abbrev clause (p : Person) : Option Nat := if p = «gechazi» then some 0 else if p = «doeg» then some 1 else none
abbrev slewPhilistine (p : Person) : Bool := decide (p = «king-david»)

def inPassage (p : Person) : Bool :=
  if p = «gechazi» then decide ((words.drop 6).take 1 = ["גחזי"]) else
  if p = «doeg» then decide ((words.drop 16).take 1 = ["דואג"]) else
  if p = «king-david» then decide ((words.drop 29).take 1 = ["דוד"]) else
  false

theorem textualCase  :
    (inPassage «gechazi» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 5).take 6 = ["זה", "גחזי", "שלקה", "על", "עסקי", "רחיצה"] ∧
     (words.drop 15).take 3 = ["זה", "דואג", "האדומי"]) ∧
    (clause «gechazi» = some 0 ∧ clause «doeg» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «gechazi» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 29).take 4 = ["דוד", "שהרג", "את", "הפלשתי"]) ∧
    (slewPhilistine «king-david» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WashbasinAndShoe
