import VerifiedTalmud.Catalog
/-! 80b:6–7. Code stoning as one and burning as two. The first flag marks the view that burning is more severe, the second that most of the condemned were to be stoned. Rabbi Shimon’s reason alone gives stoning. In the version taught, most were to be stoned, so stoning follows from the majority without Rabbi Shimon’s reason; hence the version must be changed. -/
namespace Talmud.StonedAmongBurnedReading
open Catalog

def paragraph6 : List String := ["הנסקלין", "בנשרפין:", "מתני", "ליה", "רב", "יחזקאל", "לרמי", "בריה", "הנשרפין", "בנסקלין", "ר\"ש", "אומר", "ידונו", "בסקילה", "שהשריפה", "חמורה"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "יהודה", "אבא", "לא", "תיתנייה", "הכי", "מאי", "איריא", "דשריפה", "חמורה", "תיפוק", "ליה", "דרובה", "נסקלין", "נינהו", "אלא", "היכי", "אתנייה"]

def words : List String := paragraph6 ++ paragraph7
abbrev sentenceBy (burnSevere majorityStoned : Bool) : Nat := if burnSevere || majorityStoned then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yechezkel» then decide ((words.drop 2).take 4 = ["מתני", "ליה", "רב", "יחזקאל"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 6).take 2 = ["לרמי", "בריה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 5 = ["אמר", "ליה", "רב", "יהודה", "אבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yechezkel» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 4 = ["ידונו", "בסקילה", "שהשריפה", "חמורה"]) ∧
    (sentenceBy true m = 1) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yechezkel» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 28).take 5 = ["תיפוק", "ליה", "דרובה", "נסקלין", "נינהו"]) ∧
    (sentenceBy b true = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StonedAmongBurnedReading
