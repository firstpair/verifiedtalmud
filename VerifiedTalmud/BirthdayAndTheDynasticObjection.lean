import VerifiedTalmud.Catalog
/-! 10a:10. Assume the rule against hereditary appointment as presented in this argument. Restrict the comparison to the king’s birthday and coronation of a king’s son. -/
namespace Talmud.BirthdayAndTheDynasticObjection
open Catalog

def words : List String := ["ומי", "מוקמי", "מלכא", "בר", "מלכא", "והתני", "רב", "יוסף", "(עובדיה", "א,", "ב)", "הנה", "קטן", "נתתיך", "בגוים", "שאין", "מושיבין", "מלך", "בן", "מלך", "(עובדיה", "א,", "ב)", "בזוי", "אתה", "מאד", "שאין", "להן", "לא", "כתב", "ולא", "לשון", "אלא", "מאי", "יום", "גינוסיא", "יום", "הלידה"]

inductive Occasion where | sonsCoronation | birthday deriving DecidableEq
abbrev compatible (o : Occasion) (succession : Bool) := o = .sonsCoronation → succession = true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 5 = ["שאין", "מושיבין", "מלך", "בן", "מלך"]) ∧
    (¬ compatible .sonsCoronation false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Occasion) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 6 = ["אלא", "מאי", "יום", "גינוסיא", "יום", "הלידה"]) ∧
    (compatible o false ↔ o = .birthday) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BirthdayAndTheDynasticObjection
