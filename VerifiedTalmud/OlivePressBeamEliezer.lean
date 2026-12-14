import VerifiedTalmud.Catalog
/-! 67b:4–5. The first flag selects Rabbi Eliezer’s view; the second says the part is the pressing beam; the third that the part is fixed in place; the fourth that the seller said “it and everything in it”. Fixed parts such as the vats and the lower millstone pass without saying; the upper millstone passes only with that phrase. Rabbi Eliezer holds that the beam is sold with the press whatever was said, since the press is called beit habad only because of the beam; the baraita’s first tanna does not include it. -/
namespace Talmud.OlivePressBeamEliezer
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "המוכר", "בית", "הבד", "מכר", "את", "נסרים", "ואת", "היקבים", "ואת", "המפרכות", "ואת", "הריחים", "התחתונות", "אבל", "לא", "העליונה", "ובזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "העבירים", "ולא", "את", "השקין", "ולא", "את", "המרצופין"]
def paragraph5 : List String := ["רבי", "אליעזר", "אומר", "המוכר", "בית", "הבד", "מכר", "את", "הקורה", "שלא", "נקרא", "בית", "הבד", "אלא", "על", "שום", "קורה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev partSold (eliezerView isBeam fixedInPlace saidEverythingInside : Bool) : Bool := if isBeam then eliezerView else fixedInPlace || saidEverythingInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 43).take 4 = ["רבי", "אליעזר", "אומר", "המוכר"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 10 = ["ובזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו", "הרי", "כולן", "מכורין"]) ∧
    (partSold e false false s = s ∧ partSold e false true s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 52).take 8 = ["שלא", "נקרא", "בית", "הבד", "אלא", "על", "שום", "קורה:"]) ∧
    (partSold true true f s = true ∧ partSold false true f s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.OlivePressBeamEliezer
