import VerifiedTalmud.Catalog
/-! 112a:8. The flag marks a place where the sandal is safe if left, as in Rav Yosef’s courtyard and unlike Rabbi Abbahu’s karmelit. Abaye argues that the sandal can be switched to the other foot. Rav Yosef answers that the ruling follows Rabbi Yehuda, as Rabbi Yoḥanan’s explanation implies. -/
namespace Talmud.TornSandalStrap
open Catalog

def words : List String := ["רבי", "ירמיה", "הוה", "קאזיל", "בתריה", "דר'", "אבהו", "בכרמלית", "איפסיק", "רצועה", "דסנדליה", "אמר", "ליה", "מאי", "ניעבד", "לה", "א\"ל", "שקול", "גמי", "לח", "דחזי", "למאכל", "בהמה", "וכרוך", "עילויה", "אביי", "הוה", "קאי", "קמיה", "דרב", "יוסף", "איפסיק", "ליה", "רצועה", "אמר", "ליה", "מאי", "איעביד", "ליה", "א\"ל", "שבקיה", "מאי", "שנא", "מדרבי", "ירמיה", "התם", "לא", "מינטר", "הכא", "מינטר", "והא", "מנא", "הוא", "דאי", "בעינא", "הפיכנא", "ליה", "מימין", "לשמאל", "א\"ל", "מדקמתרץ", "רבי", "יוחנן", "אליבא", "דרבי", "יהודה", "ש\"מ", "הלכה", "כרבי", "יהודה"]

abbrev mayWrap (guarded : Bool) := !guarded
abbrev stillVessel (canSwap followsYehuda : Bool) := canSwap && !followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 1 = ["אבהו"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 2 = ["דרב", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 61).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 64).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 5 = ["התם", "לא", "מינטר", "הכא", "מינטר"]) ∧
    (mayWrap g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 67).take 3 = ["הלכה", "כרבי", "יהודה"]) ∧
    (stillVessel c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TornSandalStrap
