import VerifiedTalmud.Catalog
/-! 51a:1–2. Not taught. Firstborn and tithe. -/
namespace Talmud.FirstbornAndTitheTwoNames
open Catalog

def paragraph1 : List String := ["בכור", "ומעשר", "דחלין", "על", "בעל", "מום", "קבוע", "ואין", "יוצאין", "לחולין", "ליגזז", "וליעבד", "אלא", "שם", "זבח", "לא", "קתני"]
def paragraph2 : List String := ["ומאי", "שנא", "תמורה", "שם", "תמורה", "אחת", "היא", "זבח", "איכא", "בכור", "ואיכא", "מעשר"]

def words : List String := paragraph1 ++ paragraph2
abbrev names4146 : Nat := 2

theorem textualCase  :
    ((words.drop 12).take 5 = ["אלא", "שם", "זבח", "לא", "קתני"]) ∧
    (names4146 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["זבח", "איכא", "בכור", "ואיכא", "מעשר"]) ∧
    (names4146 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornAndTitheTwoNames
