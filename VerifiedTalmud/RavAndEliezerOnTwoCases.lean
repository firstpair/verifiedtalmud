import VerifiedTalmud.Catalog
/-! 83b:9. Rav includes either anatomical case. Rabbi Eliezer limits liability to the male case. Only the female case on its own distinguishes the tests. Every case covered by Rabbi Eliezer’s test is included in Rav’s ruling. The other direction fails. -/
namespace Talmud.RavAndEliezerOnTwoCases
open Catalog

def words : List String := ["אמר", "רב", "שמואל", "בר", "יהודה", "א\"ר", "אבא", "אחוה", "דר'", "יהודה", "בר", "זבדי", "אמר", "רב", "יהודה", "אמר", "רב", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "משתי", "מקומות", "מיתיבי", "רבי", "אליעזר", "אמר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "כבזכר", "בד\"א", "בזכרות", "שלו", "אבל", "בנקבות", "שלו", "פטור"]

def broad (male female : Bool) := male || female
def restricted (male _female : Bool) := male

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 8 = ["אמר", "רב", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "משתי", "מקומות"] ∧
     (words.drop 33).take 6 = ["בזכרות", "שלו", "אבל", "בנקבות", "שלו", "פטור"]) ∧
    (broad m f ≠ restricted m f ↔ m = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 8 = ["רבי", "אליעזר", "אמר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "כבזכר"] ∧
     (words.drop 33).take 6 = ["בזכרות", "שלו", "אבל", "בנקבות", "שלו", "פטור"]) ∧
    ((restricted m f = true → broad m f = true) ∧ (broad false true = true ∧ restricted false true = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.RavAndEliezerOnTwoCases
