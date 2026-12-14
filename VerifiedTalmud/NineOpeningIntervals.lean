import VerifiedTalmud.Catalog
/-! 8a:8–14. Transcribe the day counts in order as pairs. Test the complete run from three through eleven, without extending the pattern outside it. Only the last two rows have a second count no greater than the first. -/
namespace Talmud.NineOpeningIntervals
open Catalog

def paragraph8 : List String := ["שלשה", "ימים", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"]
def paragraph9 : List String := ["ארבעה", "ימים", "טמא", "ראיתי", "פתחה", "ששה", "עשר"]
def paragraph10 : List String := ["חמשה", "ימים", "טמא", "ראיתי", "פתחה", "חמשה", "עשר", "ששה", "ימים", "טמא", "ראיתי", "פתחה", "ארבעה", "עשר"]
def paragraph11 : List String := ["שבעה", "ימים", "טמא", "ראיתי", "פתחה", "שלשה", "עשר"]
def paragraph12 : List String := ["שמונה", "ימים", "טמא", "ראיתי", "פתחה", "שנים", "עשר"]
def paragraph13 : List String := ["תשעה", "ימים", "טמא", "ראיתי", "פתחה", "אחד", "עשר"]
def paragraph14 : List String := ["עשרה", "ימים", "טמא", "ראיתי", "פתחה", "עשרה", "אחד", "עשר", "פתחה", "תשעה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def listed : List (Nat × Nat) := [(3,17),(4,16),(5,15),(6,14),(7,13),(8,12),(9,11),(10,10),(11,9)]

theorem textualCase  :
    ((words.drop 0).take 7 = ["שלשה", "ימים", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"] ∧
     (words.drop 49).take 10 = ["עשרה", "ימים", "טמא", "ראיתי", "פתחה", "עשרה", "אחד", "עשר", "פתחה", "תשעה"]) ∧
    (listed.map Prod.fst = List.range' 3 9 ∧ listed.all (fun p => p.1 + p.2 == 20) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["חמשה", "ימים", "טמא", "ראיתי", "פתחה", "חמשה", "עשר"] ∧
     (words.drop 42).take 7 = ["תשעה", "ימים", "טמא", "ראיתי", "פתחה", "אחד", "עשר"]) ∧
    (listed.filter (fun p => decide (p.2 ≤ p.1)) = [(10,10),(11,9)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineOpeningIntervals
