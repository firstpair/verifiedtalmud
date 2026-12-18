import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CatalogAdditions

namespace Talmud.GenerationReading
open Catalog

/- SOURCE: Yevamot 78a:11–14.
MODELING: Separate the contradictory transmissions of Yohanan. Extend each parent-based rule to symbolic generation numbers only to compare them. Leave Minyamin’s variant readings unresolved. -/

def child (reporter p : Person) (father mother n : Nat) :=
 p=«rabbi-yochanan-b-napacha» ∧ ((reporter=«rabbah-bar-bar-chanah» ∧ n=father+1) ∨ (reporter=«rav-dimi» ∧ n=mother+1))

def attribution12 : List String := ["מתיב", "רב", "יוסף", "רבי", "טרפון", "אומר", "יכולין", "ממזרים", "ליטהר", "כיצד", "ממזר", "נשא", "שפחה", "הולד", "עבד", "שחררו", "נמצא", "בן", "חורין", "אלמא", "בתר", "דידה", "שדינן", "ליה", "שאני", "התם", "דאמר", "קרא", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה"]
def attribution13 : List String := ["מתיב", "רבא", "אמר", "ר'", "יהודה", "מנימין", "גר", "מצרי", "היה", "לי", "חבר", "מתלמידי", "רבי", "עקיבא", "ואמר", "אני", "מצרי", "ראשון", "ונשאתי", "מצרית", "ראשונה", "אשיא", "לבני", "מצרית", "שניה", "כדי", "שיהא", "בן", "בני", "ראוי", "לבא", "בקהל", "ואי", "ס\"ד", "בתריה", "דידיה", "שדינן", "ליה", "אפילו", "ראשונה", "נמי", "הא", "אמר", "ליה", "רבי", "יוחנן", "לתנא", "תני", "ראשונה"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution12.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-tarfon» then decide ((attribution12.drop 3).take 2 = ["רבי", "טרפון"]) else
  if p = «rava» then decide ((attribution13.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution13.drop 3).take 2 = ["ר'", "יהודה"]) else
  if p = «minyamin-egyptian-sotah» then decide ((attribution13.drop 5).take 3 = ["מנימין", "גר", "מצרי"]) else
  if p = «rabbi-akiva» then decide ((attribution13.drop 12).take 2 = ["רבי", "עקיבא"]) else
  false

theorem equal (f m a b : Nat) (h : child «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» f m a) (k : child «rav-dimi» «rabbi-yochanan-b-napacha» f m b) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «minyamin-egyptian-sotah» = true ∧
     participant «rabbi-akiva» = true) ∧
    (a=b ↔ f=m) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbah-bar-bar-chanah» ≠ «rav-dimi» := by decide
  unfold child at *; grind

theorem exampleCase (a b : Nat) (h : child «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» 2 1 a) (k : child «rav-dimi» «rabbi-yochanan-b-napacha» 2 1 b) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «minyamin-egyptian-sotah» = true ∧
     participant «rabbi-akiva» = true) ∧
    (a=3 ∧ b=2) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbah-bar-bar-chanah» ≠ «rav-dimi» := by decide
  unfold child at *; grind

end Talmud.GenerationReading
