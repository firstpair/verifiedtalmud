import VerifiedTalmud.Catalog
/-! 77b:1–2. The first flag marks an intention to plant, the second that some leaves are showing. With leaves showing he did not plant, so none of these concerns applies. The flags mark that removing it needs a hoe and that it needs a spade. Removal that requires digging is forbidden on Shabbat, so such a basin counts as fixed. -/
namespace Talmud.TurnipUnderTheVine
open Catalog

def paragraph1 : List String := ["שמקצת", "עלין", "מגולין", "אינו", "חושש", "לא", "משום", "כלאים", "ולא", "משום", "מעשר", "ולא", "משום", "שביעית", "וניטלין", "בשבת"]
def paragraph2 : List String := ["לא", "צריכא", "דבעי", "מרא", "וחצינא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev concerned (intendedPlanting leavesShowing : Bool) : Bool := intendedPlanting && !leavesShowing
abbrev fixedInPlace (needsHoe needsSpade : Bool) : Bool := needsHoe || needsSpade

theorem textualCase (p : Bool) :
    ((words.drop 5).take 9 = ["לא", "משום", "כלאים", "ולא", "משום", "מעשר", "ולא", "משום", "שביעית"]) ∧
    (concerned p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 18).take 3 = ["דבעי", "מרא", "וחצינא:"]) ∧
    (fixedInPlace true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TurnipUnderTheVine
