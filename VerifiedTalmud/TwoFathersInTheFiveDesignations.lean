import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.FiveDesignations
/-! 82b:11. Apply the existing five-part division to the words of Yoḥanan’s list. Remove the initial conjunction of the fifth designation only. This tests the comparison with the closing answer, without globally merging Zimri and Shelumiel. Extract what follows “son of” inside each designation. Salu and Zuri Shaddai flank the description of the Canaanite woman. The latter receives its own explanation in the paragraph. The extraction makes no additional biographical identification. -/
namespace Talmud.TwoFathersInTheFiveDesignations
open Catalog

def words : List String := ["א\"ר", "יוחנן", "חמשה", "שמות", "יש", "לו", "זמרי", "ובן", "סלוא", "ושאול", "ובן", "הכנענית", "ושלומיאל", "בן", "צורי", "שדי", "זמרי", "על", "שנעשה", "כביצה", "המוזרת", "בן", "סלוא", "על", "שהסליא", "עונות", "של", "משפחתו", "שאול", "על", "שהשאיל", "עצמו", "לדבר", "עבירה", "בן", "הכנענית", "על", "שעשה", "מעשה", "כנען", "ומה", "שמו", "שלומיאל", "בן", "צורי", "שדי", "שמו:"]


def listed := (words.drop 6).take 10
def conclusion := (words.drop 42).take 4
def lastPatronymic := conclusion.drop 2
def patronymics := (FiveDesignations.chunks listed).filterMap fun xs =>
  if xs.head? = some "ובן" then some (xs.drop 1)
  else if xs[1]? = some "בן" then some (xs.drop 2)
  else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «zimri» then decide ((words.drop 6).take 1 = ["זמרי"]) else
  if p = «salu-father-of-zimri» then decide ((words.drop 7).take 2 = ["ובן", "סלוא"]) else
  if p = «shelumiel» then decide ((words.drop 12).take 1 = ["ושלומיאל"]) else
  if p = «zuri-shaddai» then decide ((words.drop 14).take 2 = ["צורי", "שדי"]) else
  false

theorem namesInTheConclusion :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «zimri» = true ∧
     inPassage «shelumiel» = true ∧
     inPassage «zuri-shaddai» = true ∧
     (words.drop 2).take 14 = ["חמשה", "שמות", "יש", "לו", "זמרי", "ובן", "סלוא", "ושאול", "ובן", "הכנענית", "ושלומיאל", "בן", "צורי", "שדי"] ∧
     (words.drop 40).take 7 = ["ומה", "שמו", "שלומיאל", "בן", "צורי", "שדי", "שמו:"]) ∧
    (listed = FiveDesignations.words ∧ conclusion = FiveDesignations.ending ∧ (FiveDesignations.chunks listed)[4]? = some (["ושלומיאל"] ++ conclusion.drop 1) ∧ (FiveDesignations.chunks listed).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeRelationalForms :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «salu-father-of-zimri» = true ∧
     inPassage «zuri-shaddai» = true ∧
     (words.drop 7).take 9 = ["ובן", "סלוא", "ושאול", "ובן", "הכנענית", "ושלומיאל", "בן", "צורי", "שדי"] ∧
     (words.drop 34).take 6 = ["בן", "הכנענית", "על", "שעשה", "מעשה", "כנען"]) ∧
    (patronymics = [["סלוא"], ["הכנענית"], lastPatronymic] ∧ lastPatronymic = ["צורי","שדי"] ∧ patronymics.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFathersInTheFiveDesignations
