import VerifiedTalmud.Catalog
/-! 115b:7–9. In Issi’s argument model the proposed inference as requiring both the comparison ban and an offense in the target. A relevant difference in prior permission blocks this route only. Take the independent textual argument about eating as given. With both premises of the benefit argument fixed, identify when only the first route remains. -/
namespace Talmud.IssiOrlahChallenge
open Catalog

def paragraph7 : List String := ["תניא", "איסי", "בן", "יהודה", "אומר", "מנין", "לבשר", "בחלב", "שאסור", "נאמר", "כאן", "(דברים", "יד,", "ב)", "כי", "עם", "קדוש", "אתה", "ונאמר", "להלן", "(שמות", "כב,", "ל)", "ואנשי", "קדש", "תהיון", "לי", "ובשר", "בשדה", "טרפה", "לא", "תאכלו", "מה", "להלן", "אסור", "אף", "כאן", "אסור"]
def paragraph8 : List String := ["ואין", "לי", "אלא", "באכילה", "בהנאה", "מנין", "אמרת", "ק\"ו", "ומה", "ערלה", "שלא", "נעבדה", "בה", "עבירה", "אסורה", "בהנאה", "בשר", "בחלב", "שנעבדה", "בו", "עבירה", "אינו", "דין", "שאסור", "בהנאה"]
def paragraph9 : List String := ["מה", "לערלה", "שכן", "לא", "היתה", "לה", "שעת", "הכושר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev supports (orlahBan offense priorDifference : Bool) := orlahBan && offense && !priorDifference

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 1).take 1 = ["איסי"]) else
  false

theorem textualCase (b o : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 46).take 8 = ["ומה", "ערלה", "שלא", "נעבדה", "בה", "עבירה", "אסורה", "בהנאה"] ∧
     (words.drop 63).take 8 = ["מה", "לערלה", "שכן", "לא", "היתה", "לה", "שעת", "הכושר"]) ∧
    (supports b o false ≠ supports b o true ↔ b = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence (eating diff : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 38).take 6 = ["ואין", "לי", "אלא", "באכילה", "בהנאה", "מנין"]) ∧
    ((eating = true ∧ supports true true diff = false) ↔ eating = true ∧ diff = true) := by
  refine ⟨by decide, ?_⟩
  cases eating <;> cases diff <;> decide

end Talmud.IssiOrlahChallenge
