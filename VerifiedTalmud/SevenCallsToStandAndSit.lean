import VerifiedTalmud.Catalog
/-! 4:4:3. Read one repetition as a call to stand followed by a call to sit. A pending stand adds one call to the completed pairs. Start seated and allow no interruption within the alternating sequence. -/
namespace Talmud.SevenCallsToStandAndSit
open Catalog

def words : List String := ["אֶין", "עוֹשִׂין", "מַעֲמָד", "וּמוֹשָׁב.", "עִמְדוּ", "יְקָרִים.", "שְׁבוּ", "יְקָרִים.", "שִׁבְעָה", "פְעָמִים."]

abbrev calls1798 (pairs : Nat) (standing : Bool) := 2 * pairs + (if standing then 1 else 0)

theorem textualCase  :
    ((words.drop 4).take 6 = ["עִמְדוּ", "יְקָרִים.", "שְׁבוּ", "יְקָרִים.", "שִׁבְעָה", "פְעָמִים."]) ∧
    (calls1798 7 false = 14 ∧ calls1798 6 true = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p q : Nat) (a b : Bool) :
    ((words.drop 4).take 6 = ["עִמְדוּ", "יְקָרִים.", "שְׁבוּ", "יְקָרִים.", "שִׁבְעָה", "פְעָמִים."]) ∧
    (calls1798 p a = calls1798 q b ↔ p = q ∧ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> unfold calls1798 <;> simp <;> omega

end Talmud.SevenCallsToStandAndSit
