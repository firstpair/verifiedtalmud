import VerifiedTalmud.Catalog
/-! 6a:2–3. The first flag marks plastering the roofs, the second bringing in the produce. It instructs people to do both before more rain comes. The first flag marks the first rain, the second the analogy from the last rain. Just as the last rain is for a blessing, so is the first. -/
namespace Talmud.FirstRainForABlessing
open Catalog

def paragraph2 : List String := ["ת\"ר", "יורה", "שמורה", "את", "הבריות", "להטיח", "גגותיהן", "ולהכניס", "את", "פירותיהן", "ולעשות", "כל", "צרכיהן", "דבר", "אחר", "שמרוה", "את", "הארץ", "ומשקה", "עד", "תהום", "שנאמר", "(תהלים", "סה,", "יא)", "תלמיה", "רוה", "נחת", "גדודיה", "ברביבים", "תמוגגנה", "צמחה", "תברך", "דבר", "אחר", "יורה", "שיורד", "בנחת", "ואינו", "יורד", "בזעף"]
def paragraph3 : List String := ["או", "אינו", "יורה", "אלא", "שמשיר", "את", "הפירות", "ומשטיף", "את", "הזרעים", "ומשטיף", "את", "האילנות", "ת\"ל", "מלקוש", "מה", "מלקוש", "לברכה", "אף", "יורה", "לברכה", "או", "אינו", "מלקוש", "אלא", "שמפיל", "את", "הבתים", "ומשבר", "את", "האילנות", "ומעלה", "את", "הסקאין", "ת\"ל", "יורה", "מה", "יורה", "לברכה", "אף", "מלקוש", "לברכה"]

def words : List String := paragraph2 ++ paragraph3
abbrev prepares (plaster bringIn : Bool) : Bool := plaster && bringIn
abbrev blessed (isYoreh analogyFromMalkosh : Bool) : Bool := !isYoreh || analogyFromMalkosh

theorem textualCase (b : Bool) :
    ((words.drop 2).take 5 = ["שמורה", "את", "הבריות", "להטיח", "גגותיהן"]) ∧
    (prepares true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 56).take 6 = ["מה", "מלקוש", "לברכה", "אף", "יורה", "לברכה"]) ∧
    (blessed true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FirstRainForABlessing
