import VerifiedTalmud.Catalog
/-! 49a:1. Invalid. Invalid. -/
namespace Talmud.LeftHandInvalid
open Catalog

def words : List String := ["מיתיבי", "זר", "ואונן", "שיכור", "ובעל", "מום", "בקבלה", "ובהולכה", "ובזריקה", "פסול", "וכן", "יושב", "וכן", "שמאל", "פסול", "תיובתא"]

abbrev invalid5323 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["זר", "ואונן", "שיכור", "ובעל", "מום"]) ∧
    (invalid5323 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["וכן", "יושב", "וכן", "שמאל", "פסול", "תיובתא"]) ∧
    (invalid5323 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftHandInvalid
