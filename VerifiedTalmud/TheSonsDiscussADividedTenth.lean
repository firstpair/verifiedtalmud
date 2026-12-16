import VerifiedTalmud.Catalog
/-! 23b:23. The three words after the encounter verb identify the sons of Rabbi Hiyya collectively. The father supplies their patronymic. Kahana is the visitor. The two words after the speech introduction describe a divided tenth. The page ends before giving a disposition of the portions. -/
namespace Talmud.TheSonsDiscussADividedTenth
open Catalog

def words : List String := ["כי", "סליק", "רב", "כהנא", "אשכחינהו", "לבני", "רבי", "חייא", "דיתבי", "וקאמרי", "עשרון", "שחלקו"]

abbrev encounter := words.take 5
abbrev speakers := (words.drop 5).take 3
abbrev subject104 := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 6).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 5 = ["כי", "סליק", "רב", "כהנא", "אשכחינהו"] ∧
     (words.drop 5).take 5 = ["לבני", "רבי", "חייא", "דיתבי", "וקאמרי"]) ∧
    (encounter ++ speakers = words.take 8 ∧ speakers.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 4 = ["דיתבי", "וקאמרי", "עשרון", "שחלקו"]) ∧
    (subject104.length = 2 ∧ words.drop (encounter.length + speakers.length + 2) = subject104) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSonsDiscussADividedTenth
