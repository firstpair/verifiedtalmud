import VerifiedTalmud.Catalog
/-! 92b:9. The flags mark a ruling introduced by “in truth” and a ruling known from Sinai. Every “in truth” is an established halakha. The flags mark that people commonly carry that way and that it was carried. Rabbi Yehuda (bar Ilai) adds receivers of notes; liability follows a common way of carrying, as royal scribes do. -/
namespace Talmud.RoyalScribesCarryThatWay
open Catalog

def words : List String := ["באמת", "אמרו", "האשה", "כו':", "[תנא", "כל", "באמת", "הלכה", "היא:", "רבי", "יהודה", "אומר", "אף", "מקבלי", "פתקין]:", "תנא)", "שכן", "לבלרי", "מלכות", "עושין", "כן"]

abbrev isHalakha (introducedByBeemet fromSinai : Bool) : Bool := introducedByBeemet || fromSinai
abbrev liableWay (commonPractice carried : Bool) : Bool := commonPractice && carried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["כל", "באמת", "הלכה"]) ∧
    (isHalakha true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["רבי", "יהודה", "אומר", "אף", "מקבלי"]) ∧
    (liableWay p c = true → p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.RoyalScribesCarryThatWay
