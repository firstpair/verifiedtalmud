import VerifiedTalmud.Catalog
/-! 31a:6–7. First flag: God was seeking only His own honor; second: He commanded honoring father and mother. Ulla Rabba, who gives this, has no catalog entry. The same flags: from the end of Your word, honoring parents, it is evident that its beginning is truth. -/
namespace Talmud.NationsConcededTheFirstWords
open Catalog

def paragraph6 : List String := ["דרש", "עולא", "רבה", "אפיתחא", "דבי", "נשיאה", "מאי", "דכתיב", "(תהלים", "קלח,", "ד)", "יודוך", "ה'", "כל", "מלכי", "ארץ", "כי", "שמעו", "אמרי", "פיך", "מאמר", "פיך", "לא", "נאמר", "אלא", "אמרי", "פיך", "בשעה", "שאמר", "הקב\"ה", "(שמות", "כ,", "ב)", "אנכי", "ולא", "יהיה", "לך", "אמרו", "אומות", "העולם", "לכבוד", "עצמו", "הוא", "דורש"]
def paragraph7 : List String := ["כיון", "שאמר", "(שמות", "כ,", "יא)", "כבד", "את", "אביך", "ואת", "אמך", "חזרו", "והודו", "למאמרות", "הראשונות", "רבא", "אמר", "מהכא", "(תהלים", "קיט,", "קס)", "ראש", "דברך", "אמת", "ראש", "דברך", "ולא", "סוף", "דברך", "אלא", "מסוף", "דברך", "ניכר", "שראש", "דברך", "אמת"]

def words : List String := paragraph6 ++ paragraph7
abbrev nationsConcede (selfHonorOnly honorParents : Bool) : Bool := honorParents && !selfHonorOnly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 58).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["לכבוד", "עצמו", "הוא", "דורש"]) ∧
    (nationsConcede true h = false ∧ nationsConcede false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 67).take 5 = ["ראש", "דברך", "ולא", "סוף", "דברך"]) ∧
    (nationsConcede false true = true ∧ nationsConcede s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NationsConcededTheFirstWords
