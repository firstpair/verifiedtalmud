import VerifiedTalmud.Catalog
/-! 81a:6. Six clean days precede the seventh and all are cancelled. Only the day of the sighting is cancelled, so none of the six is lost. -/
namespace Talmud.SeventhDaySighting
open Catalog

def words : List String := ["ואף", "רבי", "אושעיא", "סבר", "מטמא", "למפרע", "מדרבנן", "דתניא", "רבי", "אושעיא", "אומר", "אבל", "זב", "שראה", "בשביעי", "שלו", "סותר", "את", "שלפניו", "וא\"ל", "רבי", "יוחנן", "לא", "יסתור", "אלא", "יומו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 2).take 1 = ["אושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p lost : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 7 = ["זב", "שראה", "בשביעי", "שלו", "סותר", "את", "שלפניו"]) ∧
    (p = 6 → lost = p → p - lost = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p lost : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["לא", "יסתור", "אלא", "יומו"]) ∧
    (p = 6 → lost = 0 → p - lost = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventhDaySighting
