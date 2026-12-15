import VerifiedTalmud.Catalog
/-! 17b:8–9. Twenty-three judges and three rows of twenty-three come to ninety-two. A hundred and two (with the ten idlers) and six pairs of scribes, attendants, litigants, witnesses, conspirators and their refuters make a hundred and fourteen. -/
namespace Talmud.OneHundredFourteenForASanhedrin
open Catalog

def paragraph8 : List String := ["וכמה", "יהא", "בעיר", "ויהא", "ראויה", "לסנהדרין", "מאה", "ועשרים", "וכו':", "מאה", "ועשרים", "מאי", "עבידתייהו", "עשרים", "ושלשה", "כנגד", "סנהדרי", "קטנה", "ושלש", "שורות", "של", "עשרים", "ושלשה", "הרי", "תשעים", "ותרתי", "ועשרה", "בטלנין", "של", "בית", "הכנסת", "הרי", "מאה", "ותרי"]
def paragraph9 : List String := ["ושני", "סופרים", "ושני", "חזנין", "ושני", "בעלי", "דינין", "ושני", "עדים", "ושני", "זוממין", "ושני", "זוממי", "זוממין", "הרי", "מאה", "וארביסר"]

def words : List String := paragraph8 ++ paragraph9
abbrev courtsAndRows (court rows : Nat) : Nat := court + rows * court
abbrev withPairs (base pairs : Nat) : Nat := base + 2 * pairs

theorem textualCase (c : Nat) :
    ((words.drop 23).take 3 = ["הרי", "תשעים", "ותרתי"]) ∧
    (courtsAndRows 23 3 = 92 ∧ courtsAndRows c 0 = c) := by
  refine ⟨by decide, ?_⟩
  unfold courtsAndRows
  omega

theorem consequence (b : Nat) :
    ((words.drop 48).take 3 = ["הרי", "מאה", "וארביסר"]) ∧
    (withPairs 102 6 = 114 ∧ withPairs b 0 = b) := by
  refine ⟨by decide, ?_⟩
  unfold withPairs
  omega

end Talmud.OneHundredFourteenForASanhedrin
