import VerifiedTalmud.Catalog
/-! 77b:6. Five creatures, each with a use; the Jerusalem Talmud (Berakhot 9:2) has a similar list from Rebbi Nehorai. The snake for a skin rash and the semamit for a scorpion’s sting; the mosquito for a snake bite. -/
namespace Talmud.NothingCreatedInVain
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "מה", "שברא", "הקב\"ה", "בעולמו", "לא", "ברא", "דבר", "אחד", "לבטלה", "ברא", "שבלול", "לכתית", "ברא", "זבוב", "לצירעה", "יתוש", "לנחש", "ונחש", "לחפפית", "וסממית", "לעקרב", "היכי", "עביד", "ליה", "מייתי", "חדא", "אוכמא", "וחדא", "חיורא", "ושלקי", "להו", "ושייפי", "ליה"]

abbrev remedyFor (creature : String) : String := if creature = "snail" then "sore" else if creature = "fly" then "wasp" else if creature = "mosquito" then "snake" else if creature = "snake" then "rash" else if creature = "semamit" then "scorpion" else ""
abbrev remedies : List String := ["snail", "fly", "mosquito", "snake", "semamit"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["לא", "ברא", "דבר", "אחד", "לבטלה"]) ∧
    (remedies.length = 5 ∧ (remedies.all (fun c => remedyFor c != "")) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 4 = ["ונחש", "לחפפית", "וסממית", "לעקרב"]) ∧
    (remedyFor "snake" = "rash" ∧ remedyFor "semamit" = "scorpion" ∧ remedyFor "mosquito" = "snake") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingCreatedInVain
