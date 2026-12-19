import VerifiedTalmud.Catalog
/-! 15a:10–11. Assume the cited height or depth and area limits, or standing grain enclosing the cut area. On a straight line add two thousand cubits outside each boundary. The entire interior increases the span even when the starting point moves. The grain could have been deliberately reserved. Abaye and Rava accept natural partitions, but only a side post treated as a marker needs deliberate provision under Rava’s explanation. Hold prior reliance fixed. -/
namespace Talmud.NaturalBoundariesAndTheSidePost
open Catalog

def paragraph10 : List String := ["ת\"ש", "שבת", "בתל", "שהוא", "גבוה", "עשרה", "והוא", "מארבע", "אמות", "ועד", "בית", "סאתים", "וכן", "בנקע", "שהוא", "עמוק", "עשרה", "והוא", "מארבע", "אמות", "ועד", "בית", "סאתים", "וקמה", "קצורה", "ושיבולות", "מקיפות", "אותה", "מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]
def paragraph11 : List String := ["וכי", "תימא", "הכא", "נמי", "שעשה", "מתחילה", "לכך", "בשלמא", "קמה", "לחיי", "אלא", "תל", "ונקע", "מאי", "איכא", "למימר"]

def words : List String := paragraph10 ++ paragraph11
def context15ap12 : List String := ["אלא", "במחיצות", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מחיצה", "כי", "פליגי", "בלחי", "אביי", "לטעמיה", "דאמר", "לחי", "משום", "מחיצה", "ומחיצה", "העשויה", "מאליה", "הויא", "מחיצה", "ורבא", "לטעמיה", "דאמר", "לחי", "משום", "היכר", "אי", "עבידא", "בידים", "הויא", "היכר", "ואי", "לא", "לא", "הוי", "היכר"]
def span (inside : Nat) := 2000 + inside + 2000
def qualifies (marker sidePost deliberate : Bool) := !marker || !sidePost || deliberate
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context15ap12.drop 11).take 2 = ["אביי", "לטעמיה"]) else
  if p = «rava» then decide ((context15ap12.drop 22).take 2 = ["ורבא", "לטעמיה"]) else
  false

theorem textualCase (inside left right : Nat) :
    ((words.drop 1).take 5 = ["שבת", "בתל", "שהוא", "גבוה", "עשרה"] ∧
     (words.drop 12).take 5 = ["וכן", "בנקע", "שהוא", "עמוק", "עשרה"] ∧
     (words.drop 23).take 5 = ["וקמה", "קצורה", "ושיבולות", "מקיפות", "אותה"] ∧
     (words.drop 28).take 7 = ["מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה"]) ∧
    (inside = left + right → span inside = left + 2000 + (right + 2000) ∧ span inside - 4000 = inside) := by
  refine ⟨by decide, ?_⟩
  unfold span
  omega

theorem consequence (post deliberate : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 3 = ["שעשה", "מתחילה", "לכך"] ∧
     (words.drop 42).take 9 = ["בשלמא", "קמה", "לחיי", "אלא", "תל", "ונקע", "מאי", "איכא", "למימר"]) ∧
    (((context15ap12.drop 1).take 7 = ["במחיצות", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מחיצה"] ∧ (context15ap12.drop 14).take 3 = ["לחי", "משום", "מחיצה"] ∧ (context15ap12.drop 25).take 3 = ["לחי", "משום", "היכר"]) ∧ (qualifies true post deliberate ≠ qualifies false post deliberate ↔ post = true ∧ deliberate = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases post <;> cases deliberate <;> decide

end Talmud.NaturalBoundariesAndTheSidePost
