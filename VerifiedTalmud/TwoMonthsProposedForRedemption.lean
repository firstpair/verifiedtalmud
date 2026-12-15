import VerifiedTalmud.Catalog
/-! 11b:3–4. True for the month represents Nisan and false Tishrei. Compare only the two reported teachings. The first invokes the shofar analogy and Yehoshua the guarded night. This tests consistency of month assignments within each teaching. -/
namespace Talmud.TwoMonthsProposedForRedemption
open Catalog

def paragraph3 : List String := ["בניסן", "נגאלו", "כדאיתא", "בתשרי", "עתידין", "ליגאל", "אתיא", "שופר", "שופר", "כתיב", "הכא", "תקעו", "בחדש", "שופר", "וכתיב", "התם", "(ישעיהו", "כז,", "יג)", "ביום", "ההוא", "יתקע", "בשופר", "גדול"]
def paragraph4 : List String := ["ר'", "יהושע", "אומר", "בניסן", "נגאלו", "בניסן", "עתידין", "ליגאל", "מנלן", "אמר", "קרא", "(שמות", "יב,", "מב)", "ליל", "שמורים", "ליל", "המשומר", "ובא", "מששת", "ימי", "בראשית"]

def words : List String := paragraph3 ++ paragraph4
abbrev nisan (yehoshua futureEvent : Bool) := !futureEvent || yehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 24).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["בניסן", "נגאלו", "כדאיתא", "בתשרי", "עתידין", "ליגאל"] ∧
     (words.drop 24).take 8 = ["ר'", "יהושע", "אומר", "בניסן", "נגאלו", "בניסן", "עתידין", "ליגאל"]) ∧
    (nisan true f ≠ nisan false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 3 = ["אתיא", "שופר", "שופר"] ∧
     (words.drop 27).take 5 = ["בניסן", "נגאלו", "בניסן", "עתידין", "ליגאל"] ∧
     (words.drop 40).take 6 = ["ליל", "המשומר", "ובא", "מששת", "ימי", "בראשית"]) ∧
    (nisan y false = nisan y true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TwoMonthsProposedForRedemption
