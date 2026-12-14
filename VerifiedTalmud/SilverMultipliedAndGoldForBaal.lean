import VerifiedTalmud.Catalog
/-! 32a:13. The flags mark satiety, from “Jeshurun grew fat and kicked”, and the abundance of gold of the verse in Hosea. Rabbi Shmuel bar Naḥmani reports it. The flag marks the divine admission that the silver was multiplied for them. -/
namespace Talmud.SilverMultipliedAndGoldForBaal
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "מהכא", "(דברים", "לב,", "טו)", "וישמן", "ישרון", "ויבעט", "אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "מנין", "שחזר", "הקדוש", "ברוך", "הוא", "והודה", "לו", "למשה", "שנאמר", "(הושע", "ב,", "י)", "וכסף", "הרביתי", "להם", "וזהב", "עשו", "לבעל:"]

abbrev causeOfSin (satiety abundantGold : Bool) := satiety || abundantGold
abbrev conceded (to : Person) (silverMultiplied : Bool) : Bool := silverMultiplied && (if to = «moses» then true else false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 12).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 15).take 3 = ["אמר", "רבי", "יונתן"]) else
  if p = «moses» then decide ((words.drop 25).take 1 = ["למשה"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «moses» = true ∧
     (words.drop 7).take 3 = ["וישמן", "ישרון", "ויבעט"]) ∧
    (causeOfSin s g = false ↔ s = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «moses» = true ∧
     (words.drop 18).take 8 = ["מנין", "שחזר", "הקדוש", "ברוך", "הוא", "והודה", "לו", "למשה"]) ∧
    (conceded «moses» true = true ∧ conceded «moses» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilverMultipliedAndGoldForBaal
