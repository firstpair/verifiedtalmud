import VerifiedTalmud.Catalog
/-! 92b:4–5. The small courtyard opens with its full width into the large one, so the small one counts as part of the large but not the reverse. The first flag marks the nine in the large courtyard, the second the one in the small. Nine in the large and one in the small join; nine in the small and one in the large do not. The first flag marks excrement in the large courtyard, the second a reader in the small. Excrement in the large forbids reciting in the small; excrement in the small does not forbid reciting in the large. -/
namespace Talmud.NineInTheLargeCourtyard
open Catalog

def paragraph4 : List String := ["תשעה", "בגדולה", "ויחיד", "בקטנה", "מצטרפין", "תשעה", "בקטנה", "ואחד", "בגדולה", "אין", "מצטרפין"]
def paragraph5 : List String := ["צואה", "בגדולה", "אסור", "לקרות", "קריאת", "שמע", "בקטנה", "צואה", "בקטנה", "מותר", "לקרות", "קריאת", "שמע", "בגדולה"]

def words : List String := paragraph4 ++ paragraph5
abbrev joined (groupInLarge individualInSmall : Bool) : Bool := groupInLarge && individualInSmall
abbrev shemaForbidden (excrementInLarge readerInSmall : Bool) : Bool := excrementInLarge && readerInSmall

theorem textualCase  :
    ((words.drop 0).take 5 = ["תשעה", "בגדולה", "ויחיד", "בקטנה", "מצטרפין"]) ∧
    (joined true true = true ∧ joined false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["צואה", "בגדולה", "אסור", "לקרות", "קריאת", "שמע", "בקטנה"]) ∧
    (shemaForbidden true true = true ∧ shemaForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineInTheLargeCourtyard
