import VerifiedTalmud.Catalog
/-! 54a:4. Fix the stated four-dinar principal and one-dinar supplement. The independent model still imposes the personal obligation. Compare the proposed thresholds without resolving the dilemma. -/
namespace Talmud.FourOrFiveAndTheIndependentFifth
open Catalog

def words : List String := ["איבעיא", "להו", "חומש", "מעכב", "או", "אינו", "מעכב", "ד'", "בד'", "פריק", "ואכנפשיה", "מוסיף", "חומש", "אלמא", "חומש", "לא", "מעכב", "או", "דלמא", "ארבעה", "בחמשה", "פריק", "וחומש", "מעכב"]

abbrev redeemed (integral : Bool) (paid : Nat) := (if integral then 5 else 4) ≤ paid

theorem textualCase (n : Nat) :
    ((words.drop 7).take 6 = ["ד'", "בד'", "פריק", "ואכנפשיה", "מוסיף", "חומש"] ∧
     (words.drop 19).take 5 = ["ארבעה", "בחמשה", "פריק", "וחומש", "מעכב"]) ∧
    (redeemed false n ∧ ¬ redeemed true n ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [redeemed]; omega

theorem consequence (n : Nat) :
    ((words.drop 0).take 7 = ["איבעיא", "להו", "חומש", "מעכב", "או", "אינו", "מעכב"] ∧
     (words.drop 13).take 4 = ["אלמא", "חומש", "לא", "מעכב"]) ∧
    (redeemed true (n+1) ↔ redeemed false n) := by
  refine ⟨by decide, ?_⟩
  simp [redeemed] <;> omega

end Talmud.FourOrFiveAndTheIndependentFifth
