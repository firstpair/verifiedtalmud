import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:7–8. The flags mark that a person engages in Torah study and that it is “the Torah of the Lord” in which he delights (Psalms 1:2). Both together bring the promise that God fulfils his desires. At first the Torah is called by the name of the Holy One (“the Torah of the Lord”) and at the end by the name of the student (“his Torah”): one name of each kind, two in all. -/
namespace Talmud.TorahStudentsDesireGranted
open Catalog

def paragraph7 : List String := ["אמר", "ר'", "אבדימי", "בר", "חמא", "כל", "העוסק", "בתורה", "הקב\"ה", "עושה", "לו", "חפציו", "שנאמר", "כי", "אם", "בתורת", "ה'", "חפצו", "אמר", "רבא", "לעולם", "ילמוד", "אדם", "תורה", "במקום", "שלבו", "חפץ", "שנאמר", "כי", "אם", "בתורת", "ה'", "חפצו"]
def paragraph8 : List String := ["ואמר", "רבא", "בתחילה", "נקראת", "על", "שמו", "של", "הקב\"ה", "ולבסוף", "נקראת", "על", "שמו", "שנאמר", "בתורת", "ה'", "חפצו", "ובתורתו", "יהגה", "יומם", "ולילה"]

def words : List String := paragraph7 ++ paragraph8
abbrev desireGranted (engages inLordsTorah : Bool) : Bool := engages && inLordsTorah
abbrev namesOfTorah (divine student : Nat) : Nat := divine + student

def inPassage (p : Person) : Bool :=
  if p = «rav-avdimi-b-hama» then decide ((words.drop 2).take 3 = ["אבדימי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 33).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (e t : Bool) :
    (inPassage «rav-avdimi-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["עושה", "לו", "חפציו"]) ∧
    (desireGranted e t = true ↔ e = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

theorem consequence (g s : Nat) :
    (inPassage «rav-avdimi-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 4 = ["ולבסוף", "נקראת", "על", "שמו"]) ∧
    (g = 1 → s = 1 → namesOfTorah g s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold namesOfTorah
  omega

end Talmud.TorahStudentsDesireGranted
