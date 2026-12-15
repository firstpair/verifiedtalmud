import VerifiedTalmud.Catalog
/-! 35b:9–14. Fix a redemption requiring payment of the principal. Compare second tithe or consecrated grain before and after paying it. Use the aligned explanation of Rav Pappa’s proposal and Abaye’s distinction. Track only outstanding teruma gedola. -/
namespace Talmud.TwoIndependentObstaclesToMatzaEligibility
open Catalog

def paragraph9 : List String := ["מעשר", "שני", "והקדש", "שנפדו", "וכו':", "פשיטא", "הכא", "במאי", "עסקינן", "שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "וקא", "משמע", "לן", "דאין", "חומש", "מעכב:"]
def paragraph10 : List String := ["והכהנים", "בחלה", "ובתרומה", "וכו':", "פשיטא", "מהו", "דתימא", "מצה", "שוה", "לכל", "אדם", "בעינן", "קמ\"ל", "מצות", "מצות", "ריבה:"]
def paragraph11 : List String := ["אבל", "לא", "בטבל", "וכו':", "פשיטא", "לא", "צריכא", "בטבל", "טבול", "מדרבנן", "שזרעו", "בעציץ", "שאינו", "נקוב:"]
def paragraph12 : List String := ["ולא", "במעשר", "ראשון", "שלא", "נטלה", "תרומתו:", "פשיטא", "לא", "צריכא", "שהקדימו", "בכרי"]
def paragraph13 : List String := ["מהו", "דתימא", "כדאמר", "ליה", "רב", "פפא", "לאביי", "קא", "משמע", "לן", "כדשני", "ליה:"]
def paragraph14 : List String := ["ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו", "וכו':", "פשיטא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev redeemed (principal _fifth : Bool) := principal
abbrev requiresSeparation (pile separated : Bool) := pile && !separated
abbrev exchange := («rav-pappa»,«abaye»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 67).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 69).take 1 = ["לאביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 7 = ["שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש"] ∧
     (words.drop 19).take 3 = ["דאין", "חומש", "מעכב:"] ∧
     (words.drop 75).take 6 = ["ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו"]) ∧
    (redeemed true f = true ∧ redeemed false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 61).take 2 = ["שהקדימו", "בכרי"] ∧
     (words.drop 67).take 8 = ["רב", "פפא", "לאביי", "קא", "משמע", "לן", "כדשני", "ליה:"]) ∧
    (exchange = («rav-pappa»,«abaye») ∧ (requiresSeparation true s ≠ requiresSeparation false s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoIndependentObstaclesToMatzaEligibility
