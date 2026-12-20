import VerifiedTalmud.Catalog
/-! 61b:5, 61b:7. Hold fixed the individual peace offering requiring waving. Compare the owner’s personal participation with whether anyone waves when a priest is present. The owner need not personally take part for the rite to occur. Restrict the exclusions to the owner’s role in these offerings. Laying hands depends on the owner, whereas participation by a priest provides a route for waving even when the owner cannot act. -/
namespace Talmud.WhoWavesThePeaceOffering
open Catalog

def paragraph5 : List String := ["ואימורי", "שלמי", "יחיד", "וחזה", "ושוק", "שלהן", "אחד", "האנשים", "ואחד", "הנשים", "בישראל", "אבל", "לא", "באחרים", "מאי", "קאמר"]
def paragraph7 : List String := ["תנו", "רבנן", "בני", "ישראל", "מניפין", "ואין", "העובדי", "כוכבים", "מניפין", "בני", "ישראל", "מניפין", "ואין", "הנשים", "מניפות"]
def context61bp6 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "אחד", "אנשים", "ואחד", "נשים", "קרבנן", "טעון", "תנופה", "ותנופה", "עצמה", "בישראל", "אבל", "לא", "בידי", "נשים"]
def context61bp8 : List String := ["א\"ר", "יוסי", "מצינו", "שחלק", "הכתוב", "בין", "קרבן", "ישראל", "לקרבן", "עובדי", "כוכבים", "לקרבן", "נשים", "בסמיכה", "יכול", "נחלוק", "בתנופה"]
def context61bp9 : List String := ["לא", "מה", "לי", "חלק", "בסמיכה", "שהסמיכה", "בבעלים"]
def context61bp10 : List String := ["נחלוק", "בתנופה", "שהתנופה", "בכהנים", "אם", "כן", "מה", "תלמוד", "לומר", "בני", "ישראל", "בני", "ישראל", "מניפין", "ואין", "העובדי", "כוכבים", "מניפין", "בני", "ישראל", "מניפין", "ואין", "הנשים", "מניפות"]
def words : List String := paragraph5 ++ paragraph7

def duties (eligibleOwner priest : Bool) := (eligibleOwner, eligibleOwner || priest)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context61bp6.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context61bp8.drop 1).take 2 = ["יוסי", "מצינו"]) else
  false

theorem offering (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context61bp6.drop 5).take 7 = ["אחד", "אנשים", "ואחד", "נשים", "קרבנן", "טעון", "תנופה"] ∧
     (words.drop 6).take 10 = ["אחד", "האנשים", "ואחד", "הנשים", "בישראל", "אבל", "לא", "באחרים", "מאי", "קאמר"]) ∧
    ((duties o true).2 = true ∧ ((duties o true).1 ≠ (duties o true).2 ↔ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem contrast (o p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context61bp9.drop 5).take 2 = ["שהסמיכה", "בבעלים"] ∧
     (context61bp10.drop 2).take 2 = ["שהתנופה", "בכהנים"] ∧
     (words.drop 21).take 4 = ["ואין", "העובדי", "כוכבים", "מניפין"] ∧
     (words.drop 28).take 3 = ["ואין", "הנשים", "מניפות"]) ∧
    ((duties o p).1 ≠ (duties o p).2 ↔ o = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

end Talmud.WhoWavesThePeaceOffering
