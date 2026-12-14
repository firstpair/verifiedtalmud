import VerifiedTalmud.Catalog
/-! 27a:9. “When the sun grew hot it melted”: at four hours. The model counts hours past the fourth. The flags mark an offering at four hours and Rabbi Yehuda’s limit for the morning prayer, which the Gemara matches to it. -/
namespace Talmud.ManaMeltsAtFourHours
open Catalog

def words : List String := ["ועל", "תמיד", "של", "שחר", "שקרב", "בארבע", "שעות:", "מאן", "תנא", "להא", "דתנן", "(שמות", "טז,", "כא)", "וחם", "השמש", "ונמס", "בארבע", "שעות"]

abbrev melted (hour : Nat) : Nat := hour - 4
abbrev tamidOnTime (fourHours rabbiYehudah : Bool) := fourHours && rabbiYehudah

theorem textualCase (n : Nat) :
    ((words.drop 14).take 5 = ["וחם", "השמש", "ונמס", "בארבע", "שעות"]) ∧
    (melted 4 = 0 ∧ melted (4 + n) = n) := by
  refine ⟨by decide, ?_⟩
  unfold melted
  omega

theorem consequence (r : Bool) :
    ((words.drop 0).take 6 = ["ועל", "תמיד", "של", "שחר", "שקרב", "בארבע"]) ∧
    (tamidOnTime true true = true ∧ tamidOnTime false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ManaMeltsAtFourHours
