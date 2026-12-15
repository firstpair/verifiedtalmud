import VerifiedTalmud.Catalog
/-! 79a:13–14. Use the earlier of contractual expiry and redemption as release. This tests the possibility raised in the response. Here redemption precedes contractual expiry. Measure in whole years. -/
namespace Talmud.RedemptionBeforeTheJubilee
open Catalog

def paragraph13 : List String := ["סוף", "סוף", "לכי", "מטו", "שיתין", "שנין", "קא", "הדרא", "ארעא", "למרה", "וקא", "כליא", "קרנא", "אלא", "הכא", "במאי", "עסקינן", "בזמן", "שאין", "היובל", "נוהג", "ה\"נ", "מסתברא", "דאי", "סלקא", "דעתך", "בזמן", "שהיובל", "נוהג", "ומכלינן", "קרנא", "נצלחיה", "לציבי", "ונשקליה"]
def paragraph14 : List String := ["אי", "משום", "הא", "לא", "קשיא", "זמנין", "דשלמו", "שני", "משכנתא", "מקמי", "יובל", "אי", "נמי", "דמטו", "ליה", "זוזי", "ופריק", "לה", "ארבע", "וחמש", "שנין", "מקמי", "יובל"]

def words : List String := paragraph13 ++ paragraph14
abbrev remainder54 (jubilee released : Nat) := jubilee - released
abbrev release54 (term redemption : Nat) := min term redemption

theorem textualCase (j t r : Nat) :
    ((words.drop 39).take 6 = ["זמנין", "דשלמו", "שני", "משכנתא", "מקמי", "יובל"]) ∧
    (0 < remainder54 j (release54 t r) ↔ t < j ∨ r < j) := by
  refine ⟨by decide, ?_⟩
  unfold remainder54 release54
  omega

theorem consequence (r : Nat) :
    ((words.drop 50).take 7 = ["ופריק", "לה", "ארבע", "וחמש", "שנין", "מקמי", "יובל"]) ∧
    (remainder54 (r+4) r = 4 ∧ remainder54 (r+5) r = 5) := by
  refine ⟨by decide, ?_⟩
  unfold remainder54
  omega

end Talmud.RedemptionBeforeTheJubilee
