import VerifiedTalmud.Catalog
/-! 55b:13. False in the second position denotes the person. Compare carcass contact with contact with the saliva of a zav. Use the aligned explanation identifying the garments as the distinguishing case. -/
namespace Talmud.ThePureGarmentInTheCarcassComparison
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "אמר", "קרא", "בטהור", "טהרה", "שטהרתי", "לך", "במקום", "אחר", "טמאתי", "לך", "כאן", "ואיזה", "זה", "זה", "מגע", "נבלה"]

abbrev impure (saliva garment : Bool) := saliva || !garment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 5 = ["ואיזה", "זה", "זה", "מגע", "נבלה"]) ∧
    (impure s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 8 = ["טהרה", "שטהרתי", "לך", "במקום", "אחר", "טמאתי", "לך", "כאן"]) ∧
    ((impure false g ≠ impure true g) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ThePureGarmentInTheCarcassComparison
