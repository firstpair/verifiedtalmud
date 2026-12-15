import VerifiedTalmud.Catalog
/-! 25b:2–3. Lifting the hands is like testimony: as testimony establishes lineage, so does the priestly blessing. The first flag says he lifted his hands, the second that the presumption serves lineage. The Gemara rejects this reading in the following words. A Levite read after him, so he was called as a priest and not as a great man. The first flag says he read first, the second that a Levite read after him. -/
namespace Talmud.ReadFirstAndALeviteAfter
open Catalog

def paragraph2 : List String := ["ת\"ש", "חזקה", "לכהונה", "נשיאות", "כפים", "וחילוק", "גרנות", "ועדות", "עדות", "חזקה", "היא", "אלא", "לאו", "הכי", "קאמר", "נשיאות", "כפים", "כי", "עדות", "מה", "עדות", "ליוחסין", "אף", "נשיאות", "כפים", "ליוחסין", "לא", "עדות", "הבאה", "מכח", "חזקה", "כחזקה"]
def paragraph3 : List String := ["כי", "ההוא", "דאתא", "לקמיה", "דרבי", "אמי", "א\"ל", "מוחזקני", "בזה", "שהוא", "כהן", "א\"ל", "מה", "ראית", "אמר", "ליה", "שקרא", "ראשון", "בבית", "הכנסת", "בחזקת", "שהוא", "כהן", "או", "בחזקת", "שהוא", "גדול", "שקרא", "אחריו", "לוי", "והעלהו", "ר'", "אמי", "לכהונה", "על", "פיו"]

def words : List String := paragraph2 ++ paragraph3
abbrev likeTestimony (liftingHands forLineage : Bool) : Bool := liftingHands && forLineage
abbrev presumedPriest (readFirst leviteAfter : Bool) : Bool := readFirst && leviteAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 34).take 4 = ["דאתא", "לקמיה", "דרבי", "אמי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 15).take 4 = ["נשיאות", "כפים", "כי", "עדות"]) ∧
    (likeTestimony true true = true ∧ likeTestimony l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 59).take 3 = ["שקרא", "אחריו", "לוי"]) ∧
    (presumedPriest true true = true ∧ presumedPriest r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReadFirstAndALeviteAfter
