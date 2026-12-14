import VerifiedTalmud.Catalog
/-! 116b:13. A true flag marks rennet from an animal slaughtered by a gentile, a false flag rennet from a carcass. Rabbi Shimon bar Abba links the stringency to Rabbi Eliezer’s presumption about intent. The model compares the two sources only. -/
namespace Talmud.RennetSourceRule
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "מעמידין", "בקבת", "נבלות", "ואין", "מעמידין", "בקבת", "שחיטת", "עובד", "כוכבים", "אמר", "לפניו", "רבי", "שמעון", "בר", "אבא", "כמאן", "כרבי", "אליעזר", "דאמר", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]

abbrev allowed (gentileSlaughter : Bool) := !gentileSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 20).take 3 = ["שמעון", "בר", "אבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 1 = ["אליעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 9 = ["מעמידין", "בקבת", "נבלות", "ואין", "מעמידין", "בקבת", "שחיטת", "עובד", "כוכבים"]) ∧
    (allowed g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 6 = ["סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]) ∧
    (allowed a ≠ allowed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RennetSourceRule
