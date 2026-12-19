import VerifiedTalmud.Catalog
/-! 87b:13–15. Ravina applies the measures to outlets. Use the explicit strict cutoffs at 87a:14 in whole handbreadths. The Rabbis exclude three and Rabban Shimon ben Gamliel excludes four. For the next Mishnah record the two alternative placements. A partition of ten handbreadths on either side suffices for this condition. This test does not pool two separate short partitions. -/
namespace Talmud.ChannelOutletsAndBalconyHeight
open Catalog

def paragraph13 : List String := ["רבינא", "אמר", "כגון", "דעבד", "לה", "ניפקי", "אפומה"]
def paragraph14 : List String := ["ואזדו", "רבנן", "לטעמייהו", "ור'", "שמעון", "בן", "גמליאל", "לטעמיה:"]
def paragraph15 : List String := ["מתני׳", "גזוזטרא", "שהיא", "למעלה", "מן", "המים", "אין", "ממלאין", "הימנה", "בשבת", "אלא", "אם", "כן", "עשו", "לה", "מחיצה", "גבוהה", "עשרה", "טפחים", "בין", "מלמעלה", "בין", "מלמטה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def context87bp13 : List String := ["רבינא", "אמר", "כגון", "דעבד", "לה", "ניפקי", "אפומה"]
def context87bp14 : List String := ["ואזדו", "רבנן", "לטעמייהו", "ור'", "שמעון", "בן", "גמליאל", "לטעמיה:"]
def context87ap14 : List String := ["תניא", "אידך", "אמת", "המים", "העוברת", "בין", "החלונות", "פחות", "מג'", "משלשל", "דלי", "וממלא", "ג'", "אין", "משלשל", "דלי", "וממלא", "רשב\"ג", "אומר", "פחות", "מד'", "משלשל", "דלי", "וממלא", "ד'", "אין", "משלשל", "דלי", "וממלא"]
def closedGap (limit gap : Nat) := gap < limit
def balcony (top bottom : Nat) := 10 ≤ top ∨ 10 ≤ bottom
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context87bp13.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context87bp14.drop 3).take 4 = ["ור'", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 5 = ["כגון", "דעבד", "לה", "ניפקי", "אפומה"] ∧
     (words.drop 7).take 3 = ["ואזדו", "רבנן", "לטעמייהו"] ∧
     (words.drop 14).take 1 = ["לטעמיה:"]) ∧
    (((context87ap14.drop 7).take 10 = ["פחות", "מג'", "משלשל", "דלי", "וממלא", "ג'", "אין", "משלשל", "דלי", "וממלא"] ∧ (context87ap14.drop 19).take 10 = ["פחות", "מד'", "משלשל", "דלי", "וממלא", "ד'", "אין", "משלשל", "דלי", "וממלא"]) ∧ ((closedGap 4 n ∧ ¬ closedGap 3 n) ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold closedGap
  omega

theorem consequence (a b : Nat) :
    ((words.drop 16).take 5 = ["גזוזטרא", "שהיא", "למעלה", "מן", "המים"] ∧
     (words.drop 30).take 8 = ["מחיצה", "גבוהה", "עשרה", "טפחים", "בין", "מלמעלה", "בין", "מלמטה"]) ∧
    ((balcony a b ↔ balcony b a) ∧ (¬ balcony a b ↔ a < 10 ∧ b < 10)) := by
  refine ⟨by decide, ?_⟩
  unfold balcony
  omega

end Talmud.ChannelOutletsAndBalconyHeight
