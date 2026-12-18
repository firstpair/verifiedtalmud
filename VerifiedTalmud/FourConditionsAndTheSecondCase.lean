import VerifiedTalmud.Catalog
/-! 66b:2. Use four independent flags for the age category, prior status, betrothal and residence in the father’s household. This tests eligibility for the specific category in the Mishnah. Follow the aligned explanation by changing only the prior-status flag. The model distinguishes the categories without inferring exemption from all liability. -/
namespace Talmud.FourConditionsAndTheSecondCase
open Catalog

def words : List String := ["מתני׳", "הבא", "על", "נערה", "המאורסה", "אינו", "חייב", "עד", "שתהא", "נערה", "בתולה", "מאורסה", "והיא", "בבית", "אביה", "באו", "עליה", "שנים", "הראשון", "בסקילה", "והשני", "בחנק:"]

abbrev specified1714 (age virgin betrothed home : Bool) := age && virgin && betrothed && home

theorem textualCase (a v b h : Bool) :
    ((words.drop 7).take 8 = ["עד", "שתהא", "נערה", "בתולה", "מאורסה", "והיא", "בבית", "אביה"]) ∧
    (specified1714 a v b h = true ↔ a = true ∧ v = true ∧ b = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> cases b <;> cases h <;> decide

theorem consequence (a b h : Bool) :
    ((words.drop 15).take 3 = ["באו", "עליה", "שנים"] ∧
     (words.drop 18).take 4 = ["הראשון", "בסקילה", "והשני", "בחנק:"]) ∧
    (specified1714 a true b h ≠ specified1714 a false b h ↔ a = true ∧ b = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases h <;> decide

end Talmud.FourConditionsAndTheSecondCase
