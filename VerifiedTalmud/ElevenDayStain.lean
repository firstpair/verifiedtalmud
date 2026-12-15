import VerifiedTalmud.Catalog
/-! 71b:18–19. The flags mark Beit Shammai’s view and immersion that same evening. She saw blood on the eleventh day and immersed that evening. The flags mark Beit Shammai’s view and immersion on the same day; on Beit Shammai’s view they are liable. -/
namespace Talmud.ElevenDayStain
open Catalog

def paragraph18 : List String := ["מתני׳", "הרואה", "יום", "אחד", "עשר", "וטבלה", "לערב", "ומשמשה"]
def paragraph19 : List String := ["ב\"ש", "אומר", "מטמאין", "משכב", "ומושב", "וחייבין", "בקרבן"]

def words : List String := paragraph18 ++ paragraph19
abbrev liable (shammai immersedSameDay : Bool) : Bool := shammai && immersedSameDay

theorem textualCase (i : Bool) :
    ((words.drop 1).take 6 = ["הרואה", "יום", "אחד", "עשר", "וטבלה", "לערב"]) ∧
    (liable false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 8).take 7 = ["ב\"ש", "אומר", "מטמאין", "משכב", "ומושב", "וחייבין", "בקרבן"]) ∧
    (liable true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ElevenDayStain
