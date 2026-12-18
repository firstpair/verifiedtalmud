import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 45b:2–3. A half-slave betrothed a Jewish woman, so his free side has a married woman; the case requires both the betrothal and the half-slave status. According to the one who disqualifies the child, he disqualifies it even from an unmarried woman, since betrothal does not take effect between her and a slave. The first flag is the disqualifying view; the second that betrothal could take effect. -/
namespace Talmud.HalfSlaveWhoBetrothedAJewishWoman
open Catalog

def paragraph2 : List String := ["כי", "איתמר", "דרב", "יהודה", "כגון", "דקדיש", "בת", "ישראל", "דנמצא", "צד", "עבדות", "שבו", "משתמש", "באשת", "איש"]
def paragraph3 : List String := ["והאמרי", "נהרדעי", "משמיה", "דרבי", "יעקב", "לדברי", "הפוסל", "פוסל", "אפילו", "בפנויה", "לדברי", "המכשיר", "מכשיר", "אפי'", "באשת", "איש"]

def words : List String := paragraph2 ++ paragraph3
abbrev freeSideMarried (betrothed halfSlave : Bool) : Bool := betrothed && halfSlave
abbrev mamzer (disqualifier betrothalTakes : Bool) : Bool := disqualifier && !betrothalTakes

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["דרב", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-nehardea-report» then decide ((paragraph3.drop 3).take 2 = ["דרבי", "יעקב"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rabbi-yaakov-nehardea-report» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 3 = ["משתמש", "באשת", "איש"]) ∧
    (freeSideMarried true true = true ∧ freeSideMarried false h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (participant «rabbi-yaakov-nehardea-report» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 5 = ["לדברי", "הפוסל", "פוסל", "אפילו", "בפנויה"]) ∧
    (mamzer true false = true ∧ mamzer false b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HalfSlaveWhoBetrothedAJewishWoman
