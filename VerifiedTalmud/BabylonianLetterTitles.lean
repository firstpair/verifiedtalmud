import VerifiedTalmud.Catalog
/-! 95b:10. Code “our master” as 1 and “our colleague” as 2. The letters after Rav’s death use the second form. -/
namespace Talmud.BabylonianLetterTitles
open Catalog

def words : List String := ["כולהו", "שני", "דרב", "הוה", "כתב", "ליה", "רבי", "יוחנן", "לקדם", "רבינו", "שבבבל", "כי", "נח", "נפשיה", "הוה", "כתב", "לשמואל", "לקדם", "חבירינו", "שבבבל", "אמר", "לא", "ידע", "לי", "מידי", "דרביה", "אנא", "כתב", "שדר", "ליה", "עיבורא", "דשיתין", "שני", "אמר", "השתא", "חושבנא", "בעלמא", "ידע"]

abbrev addressedAs (p : Person) : Nat := if p = «rav» then 1 else if p = «shmuel-(amora)» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["לקדם", "רבינו", "שבבבל"]) ∧
    (addressedAs «rav» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 3 = ["לקדם", "חבירינו", "שבבבל"]) ∧
    (addressedAs «shmuel-(amora)» = 2 ∧ addressedAs «rav» ≠ addressedAs «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianLetterTitles
