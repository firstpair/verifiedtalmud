import VerifiedTalmud.Catalog
/-! 22b:13–14. The first flag is the stricter view of Rabbi Asi (or Rabbi Aḥa), the second that the animal lifted a foreleg and a hind leg, the third that it walked its full length. The first tanna requires only the lifting; the stricter view requires the full length. The Sage of the stricter view is left unnamed: the baraita’s Rabbi Asi or Rabbi Aḥa is not settled by the catalog. The number is a kind: 0 an animal, 1 an adult slave, 2 a minor slave. An animal goes by its owner’s will, an adult slave by his own; Rav Ashi treats a minor slave like an animal, so calling acquires him. -/
namespace Talmud.AcquiringAnimalAndMinorSlaveByCalling
open Catalog

def paragraph13 : List String := ["כיצד", "במשיכה", "קורא", "לה", "והיא", "באה", "או", "שהכישה", "במקל", "ורצתה", "לפניו", "כיון", "שעקרה", "יד", "ורגל", "קנאה", "רבי", "אסי", "ואמרי", "לה", "ר'", "אחא", "אומר", "עד", "שתהלך", "לפניו", "מלא", "קומתה"]
def paragraph14 : List String := ["אמרי", "בהמה", "אדעתא", "דמרה", "אזלה", "עבד", "אדעתיה", "דנפשיה", "קאזיל", "אמר", "רב", "אשי", "עבד", "קטן", "כבהמה", "דמי"]

def words : List String := paragraph13 ++ paragraph14
abbrev acquiredAnimal (strict handFoot fullLength : Bool) : Bool := if strict then fullLength else handFoot
abbrev byCalling (p : Person) (kind : Nat) : Bool := if p = «rav-ashi» then kind != 1 else kind == 0

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 38).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["כיון", "שעקרה", "יד", "ורגל", "קנאה"]) ∧
    (acquiredAnimal false h l = h ∧ acquiredAnimal true h l = l) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 37).take 7 = ["אמר", "רב", "אשי", "עבד", "קטן", "כבהמה", "דמי"]) ∧
    (byCalling «rav-ashi» 2 = true ∧ byCalling «rav-ashi» 0 = true ∧ byCalling «rav-ashi» 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquiringAnimalAndMinorSlaveByCalling
