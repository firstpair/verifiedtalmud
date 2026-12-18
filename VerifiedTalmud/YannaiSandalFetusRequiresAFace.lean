import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:12–13. First flag: the discharge is a sandal; second: it has the shape of a face. Rav Yehuda in Shmuel’s name: a sandal counts only with a face. Rav Adda reports through Rav Yosef that Rabbi Yitzḥak includes even a face at the back. First flag: the faceless sandal is deemed pure; second: a sandal always comes with a twin. Purifying it would purify the birth of the twin as well. -/
namespace Talmud.YannaiSandalFetusRequiresAFace
open Catalog

def paragraph12 : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "הלכה", "סנדל", "צריך", "צורת", "פנים", "...", "א\"ר", "אדא", "א\"ר", "יוסף", "א\"ר", "יצחק", "סנדל", "צריך", "צורת", "פנים", "ואפי'", "מאחוריו", "משל", "לאדם", "שסטר", "את", "חבירו", "והחזיר", "פניו", "לאחוריו"]
def paragraph13 : List String := ["בימי", "רבי", "ינאי", "בקשו", "לטהר", "את", "הסנדל", "שאין", "לו", "צורת", "פנים", "אמר", "להם", "ר'", "ינאי", "טיהרתם", "את", "הוולדות"]

def words : List String := paragraph12 ++ paragraph13
abbrev isOffspring (sandal hasFace : Bool) : Bool := !sandal || hasFace
abbrev purifiesBirths (purifySandal alwaysTwin : Bool) : Bool := purifySandal && alwaysTwin

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 31).take 2 = ["רבי", "ינאי"]) else
  if p = «rav-adda-reporting-yosef» then decide ((words.drop 11).take 1 = ["אדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 1 = ["יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 15).take 1 = ["יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-adda-reporting-yosef» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 5 = ["הלכה", "סנדל", "צריך", "צורת", "פנים"]) ∧
    (isOffspring true true = true ∧ isOffspring true false = false ∧ isOffspring false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 45).take 3 = ["טיהרתם", "את", "הוולדות"]) ∧
    (purifiesBirths true true = true ∧ purifiesBirths false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YannaiSandalFetusRequiresAFace
