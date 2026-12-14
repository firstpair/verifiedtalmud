import VerifiedTalmud.Catalog
/-! 58b:8–9. The flags record that the husband can compel her to work and the view of Rabbi Meir; Rabbi Yoḥanan HaSandlar holds it is not consecrated. He can compel her to work, so it is as though he said “let your hands be consecrated to their maker.” -/
namespace Talmud.SurplusOfTheWifesEarnings
open Catalog

def paragraph8 : List String := ["סיפא", "איצטריך", "ליה", "מותר", "רבי", "מאיר", "אומר", "הקדש", "רבי", "יוחנן", "הסנדלר", "אומר", "חולין"]
def paragraph9 : List String := ["ופליגא", "דריש", "לקיש", "דאמר", "ריש", "לקיש", "לא", "תימא", "טעמא", "דרבי", "מאיר", "משום", "דקסבר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "אלא", "טעמא", "דרבי", "מאיר", "מתוך", "שיכול", "לכופה", "למעשה", "ידיה", "נעשה", "כאומר", "לה", "יקדשו", "ידיך", "לעושיהם"]

def words : List String := paragraph8 ++ paragraph9
abbrev surplusSacred (husbandCompels meirView : Bool) := husbandCompels && meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 4 = ["רבי", "מאיר", "אומר", "הקדש"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 8).take 4 = ["רבי", "יוחנן", "הסנדלר", "אומר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["דאמר", "ריש", "לקיש", "לא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 9 = ["רבי", "מאיר", "אומר", "הקדש", "רבי", "יוחנן", "הסנדלר", "אומר", "חולין"]) ∧
    (surplusSacred true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 36).take 5 = ["מתוך", "שיכול", "לכופה", "למעשה", "ידיה"]) ∧
    (surplusSacred c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SurplusOfTheWifesEarnings
