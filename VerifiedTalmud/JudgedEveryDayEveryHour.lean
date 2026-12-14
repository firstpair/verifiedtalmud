import VerifiedTalmud.Catalog
/-! 16a:7. The second flag marks the view of Rabbi Yose, who is not linked. Without it judgment falls on the New Year alone. Rabbi Yose takes “You visit him every morning” and Rabbi Natan “You try him every moment”. -/
namespace Talmud.JudgedEveryDayEveryHour
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "אדם", "נידון", "בכל", "יום", "שנאמר", "(איוב", "ז,", "יח)", "ותפקדנו", "לבקרים", "רבי", "נתן", "אומר", "אדם", "נידון", "בכל", "שעה", "שנא'", "(איוב", "ז,", "יח)", "לרגעים", "תבחננו"]

abbrev judgedNow (newYear dailyView : Bool) := newYear || dailyView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 3).take 4 = ["אדם", "נידון", "בכל", "יום"]) ∧
    (judgedNow false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y n : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 24).take 2 = ["לרגעים", "תבחננו"]) ∧
    (y = 1 → n = 1 → y + n = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JudgedEveryDayEveryHour
