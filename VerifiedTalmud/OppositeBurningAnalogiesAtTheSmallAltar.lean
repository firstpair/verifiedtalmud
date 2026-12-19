import VerifiedTalmud.Catalog
/-! 120a:17. The previous analogy uses piggul as an invalid precedent. The alternative uses removal beyond the boundary as a valid precedent at the private altar. Both share the burning feature, which therefore cannot choose the outcome. Severity concerning blemishes supports the proposed inference from birds. The continuation distinguishes fitness of a non-priest, then invokes an independent verse to align the time rules. -/
namespace Talmud.OppositeBurningAnalogiesAtTheSmallAltar
open Catalog

def words : List String := ["או", "כלך", "לדרך", "זו)", "דהא", "אמרה", "תורה", "לן", "ישרף", "ויוצא", "ישרף", "מה", "יוצא", "כשר", "בבמה", "אף", "לן", "כשר", "בבמה", "ולאו", "ק\"ו", "הוא", "מעופות"]

def context120ap16 : List String := ["ת\"ר", "מנין", "לעשות", "זמן", "בבמה", "קטנה", "כבמה", "גדולה", "(אמרה", "תורה", "לן", "ישרף)", "ופיגול", "ישרף", "מה", "פיגול", "פסול", "בבמה", "אף", "לן", "פסול", "בבמה"]
def context120bp1 : List String := ["מה", "עופות", "שאין", "המום", "פוסל", "בהן", "זמן", "פוסל", "בהן", "קדשי", "במה", "קטנה", "שהמום", "פוסל", "בהן", "אינו", "דין", "שזמן", "פוסל", "בהן"]
def context120bp2 : List String := ["מה", "לעופות", "שכן", "אין", "הזר", "כשר", "בהן", "תאמר", "בבמה", "קטנה", "שהזר", "כשר", "בה", "לא", "יהא", "זמן", "פסול", "בה", "ת\"ל", "(ויקרא", "ז,", "יא)", "וזאת", "תורת", "זבח", "השלמים", "לעשות", "זמן", "במה", "קטנה", "כזמן", "במה", "גדולה:"]
def byBurning (bothBurn invalid : Bool) := bothBurn && invalid
def enough (stricter counter scriptural : Bool) := (stricter && !counter) || scriptural

theorem textualCase (answer : Bool) :
    ((words.drop 4).take 7 = ["דהא", "אמרה", "תורה", "לן", "ישרף", "ויוצא", "ישרף"] ∧
     (words.drop 11).take 8 = ["מה", "יוצא", "כשר", "בבמה", "אף", "לן", "כשר", "בבמה"]) ∧
    (((context120ap16.drop 14).take 8 = ["מה", "פיגול", "פסול", "בבמה", "אף", "לן", "פסול", "בבמה"]) ∧ (byBurning true true ≠ byBurning true false ∧ byBurning true answer = answer)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases answer <;> decide

theorem consequence (counter : Bool) :
    ((words.drop 19).take 4 = ["ולאו", "ק\"ו", "הוא", "מעופות"]) ∧
    (((context120bp1.drop 0).take 9 = ["מה", "עופות", "שאין", "המום", "פוסל", "בהן", "זמן", "פוסל", "בהן"] ∧ (context120bp2.drop 0).take 7 = ["מה", "לעופות", "שכן", "אין", "הזר", "כשר", "בהן"] ∧ (context120bp2.drop 26).take 7 = ["לעשות", "זמן", "במה", "קטנה", "כזמן", "במה", "גדולה:"]) ∧ (enough true counter true ≠ enough true counter false ↔ counter = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases counter <;> decide

end Talmud.OppositeBurningAnalogiesAtTheSmallAltar
