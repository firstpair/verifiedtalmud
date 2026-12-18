import VerifiedTalmud.Catalog
/-! 12a:5–6. The flag says whether it is outside the time and place. No concern. -/
namespace Talmud.SplatteringAndTheFestival
open Catalog

def paragraph5 : List String := ["רבה", "בר", "עולא", "אמר", "לא", "חשו", "להם", "חכמים", "משום", "צינורא"]
def paragraph6 : List String := ["דכוותה", "ה\"נ", "לא", "חשו", "להם", "חכמים", "משום", "לפני", "אידיהן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev concern3195 (outsideTimeAndPlace : Bool) : Bool := !outsideTimeAndPlace

theorem textualCase  :
    ((words.drop 0).take 10 = ["רבה", "בר", "עולא", "אמר", "לא", "חשו", "להם", "חכמים", "משום", "צינורא"]) ∧
    (concern3195 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["דכוותה", "ה\"נ", "לא", "חשו", "להם", "חכמים", "משום", "לפני", "אידיהן:"]) ∧
    (concern3195 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SplatteringAndTheFestival
