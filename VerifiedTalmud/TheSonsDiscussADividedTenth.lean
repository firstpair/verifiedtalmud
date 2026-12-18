import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:23. The three words after the encounter verb identify the sons of Rabbi Hiyya collectively. The father supplies their patronymic. Kahana is the visitor, and the sons ask him about the divided measure. The exchange continues on 24a. The two words after the speech introduction describe a divided tenth. The page ends before giving a disposition of the portions. -/
namespace Talmud.TheSonsDiscussADividedTenth
open Catalog

def words : List String := ["כי", "סליק", "רב", "כהנא", "אשכחינהו", "לבני", "רבי", "חייא", "דיתבי", "וקאמרי", "עשרון", "שחלקו"]

abbrev encounter := words.take 5
abbrev speakers := (words.drop 5).take 3
abbrev subject104 := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 6).take 2 = ["רבי", "חייא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 2).take 2 = ["רב", "כהנא"]) else
  if p = «sons-of-hiyya-menachot» then decide ((words.drop 5).take 1 = ["לבני"]) else
  false

theorem textualCase  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «sons-of-hiyya-menachot» = true ∧
     inPassage «rabbi-chiyya» = true ∧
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
