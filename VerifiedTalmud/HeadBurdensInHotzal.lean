import VerifiedTalmud.Catalog
/-! 92b:1. Rav reports Rabbi Hiyya at 92a:9. The final version exempts a burden on the head. Liability follows only the general manner of carrying. The rejected version also counts the local custom. The two differ only for the people of Hotzal carrying in a way that is not general. -/
namespace Talmud.HeadBurdensInHotzal
open Catalog

def words : List String := ["ואת\"ל", "אנשי", "הוצל", "עושין", "כן", "בטלה", "דעתן", "אצל", "כל", "אדם:"]

def context92ap9 : List String := ["אמר", "רב", "משום", "רבי", "חייא", "המוציא", "משאוי", "בשבת", "על", "ראשו", "חייב", "חטאת", "שכן", "אנשי", "הוצל", "עושין", "כן", "ואנשי", "הוצל", "רובא", "דעלמא", "אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "משום", "רבי", "חייא", "אחד", "מבני", "הוצל", "שהוציא", "משוי", "על", "ראשו", "בשבת", "חייב", "שכן", "בני", "עירו", "עושין", "כן", "ותיבטל", "דעתו", "אצל", "כל", "אדם", "אלא", "אי", "איתמר", "הכי", "איתמר", "המוציא", "משוי", "על", "ראשו", "פטור"]
abbrev liable2162 (typical _custom : Bool) := typical
abbrev rejected2162 (typical custom : Bool) := typical || custom
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context92ap9.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-chiyya» then decide ((context92ap9.drop 3).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (g l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 5 = ["בטלה", "דעתן", "אצל", "כל", "אדם:"]) ∧
    (liable2162 g l = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

theorem consequence (g l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 5 = ["ואת\"ל", "אנשי", "הוצל", "עושין", "כן"]) ∧
    (rejected2162 g l ≠ liable2162 g l ↔ g = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

end Talmud.HeadBurdensInHotzal
