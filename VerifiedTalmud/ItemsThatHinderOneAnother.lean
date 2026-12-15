import VerifiedTalmud.Catalog
/-! 27a:13–14. Two kinds of the nazirite, three of the red heifer, four of the thanks offering, four of the lulav and four of the leper make seventeen. The input counts the sprinklings. The seven hinder one another, so six are not enough. -/
namespace Talmud.ItemsThatHinderOneAnother
open Catalog

def paragraph13 : List String := ["ב'", "מינים", "שבנזיר", "ג'", "שבפרה", "וד'", "שבתודה", "וד'", "שבלולב", "וארבע", "שבמצורע", "מעכבין", "זה", "את", "זה"]
def paragraph14 : List String := ["שבעה", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו", "ז'", "הזיות", "שעל", "בין", "הבדים", "שעל", "הפרכת", "שעל", "מזבח", "הזהב", "מעכבות", "זו", "את", "זו:"]

def words : List String := paragraph13 ++ paragraph14
abbrev total (a b c d e : Nat) : Nat := a + b + c + d + e
abbrev sprinklingValid (done : Nat) : Bool := done == 7

theorem textualCase  :
    ((words.drop 0).take 11 = ["ב'", "מינים", "שבנזיר", "ג'", "שבפרה", "וד'", "שבתודה", "וד'", "שבלולב", "וארבע", "שבמצורע"]) ∧
    (total 2 3 4 4 4 = 17) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["שבעה", "הזאות", "שבפרה", "מעכבות", "זו", "את", "זו"]) ∧
    (sprinklingValid 7 = true ∧ sprinklingValid 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItemsThatHinderOneAnother
