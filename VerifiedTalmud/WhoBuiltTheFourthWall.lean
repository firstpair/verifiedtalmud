import VerifiedTalmud.Catalog
/-! 4b:17. View 0 is the first Tanna, view 1 Rabbi Yosei; the flag marks that the surrounded owner built the fourth wall himself. For the first Tanna he pays whoever built it. He pays only if he built the fourth wall himself and so showed he wants the fence. -/
namespace Talmud.WhoBuiltTheFourthWall
open Catalog

def words : List String := ["לישנא", "אחרינא", "מקיף", "וניקף", "איכא", "בינייהו", "ת\"ק", "סבר", "אם", "גדר", "מקיף", "את", "הרביעית", "נמי", "יהיב", "ליה", "ורבי", "יוסי", "סבר", "אם", "עמד", "ניקף", "וגדר", "את", "הרביעית", "הוא", "דיהיב", "ליה", "דגלי", "דעתיה", "דניחא", "ליה", "אבל", "אם", "גדר", "מקיף", "לא", "יהיב", "ליה", "מידי"]

abbrev pays (view : Nat) (surroundedBuilt : Bool) : Bool := if view = 0 then true else surroundedBuilt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 10 = ["ת\"ק", "סבר", "אם", "גדר", "מקיף", "את", "הרביעית", "נמי", "יהיב", "ליה"]) ∧
    (pays 0 b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 32).take 8 = ["אבל", "אם", "גדר", "מקיף", "לא", "יהיב", "ליה", "מידי"]) ∧
    (pays 1 b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhoBuiltTheFourthWall
