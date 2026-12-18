import VerifiedTalmud.Catalog
/-! 83b:3–4. Assume eligibility for the gifts. The husband cannot annul this vow under the mishna. The three listed entitlements are treated separately from a voluntary benefit. In the second case hold entitlement to priestly or Levitical gifts fixed. Naming a subset redirects the gifts to others, whereas the general vow cannot prevent collection. -/
namespace Talmud.GiftsForThePoorAndNamedRecipients
open Catalog

def paragraph3 : List String := ["מתני׳", "קונם", "שאני", "נהנה", "לבריות", "אינו", "יכול", "להפר", "ויכולה", "היא", "ליהנות", "בלקט", "שכחה", "ובפאה"]
def paragraph4 : List String := ["קונם", "כהנים", "לוים", "נהנים", "לי", "יטלו", "על", "כרחו", "כהנים", "אלו", "ולוים", "אלו", "נהנים", "לי", "יטלו", "אחרים"]

def words : List String := paragraph3 ++ paragraph4
abbrev gifts1431 := ["gleanings","forgotten sheaves","field corner"]
abbrev take1431 (specific named : Bool) := !specific || !named

theorem textualCase  :
    ((words.drop 5).take 9 = ["אינו", "יכול", "להפר", "ויכולה", "היא", "ליהנות", "בלקט", "שכחה", "ובפאה"]) ∧
    (gifts1431.Nodup ∧ gifts1431.length = 3 ∧ "field corner" ∈ gifts1431 ∧ "voluntary gift" ∉ gifts1431) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 15).take 7 = ["כהנים", "לוים", "נהנים", "לי", "יטלו", "על", "כרחו"] ∧
     (words.drop 22).take 8 = ["כהנים", "אלו", "ולוים", "אלו", "נהנים", "לי", "יטלו", "אחרים"]) ∧
    (take1431 false n ≠ take1431 true n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.GiftsForThePoorAndNamedRecipients
