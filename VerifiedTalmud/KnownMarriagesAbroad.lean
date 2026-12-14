import VerifiedTalmud.Catalog
/-! 18b:3–4. The reply says the Sages’ marriages were publicly known. Count clean days. -/
namespace Talmud.KnownMarriagesAbroad
open Catalog

def paragraph3 : List String := ["והתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "לא", "ישא", "אדם", "אשה", "במדינה", "זו", "וילך", "וישא", "אשה", "במדינה", "אחרת", "שמא", "יזדווגו", "זה", "אצל", "זה", "ונמצא", "אח", "נושא", "אחותו", "(ואב", "נושא", "בתו)", "וממלא", "כל", "העולם", "כולו", "ממזרות", "ועל", "זה", "נאמר", "(ויקרא", "יט,", "כט)", "ומלאה", "הארץ", "זמה", "אמרי", "רבנן", "קלא", "אית", "להו"]
def paragraph4 : List String := ["והאמר", "רבא", "תבעוה", "להנשא", "ונתפייסה", "צריכה", "לישב", "שבעה", "נקיים", "רבנן", "אודועי", "הוו", "מודעו", "להו", "מקדם", "הוו", "מקדמי", "ומשדרי", "שלוחא"]

def words : List String := paragraph3 ++ paragraph4
abbrev risk (known : Bool) := !known

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 48).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 45).take 3 = ["קלא", "אית", "להו"]) ∧
    (risk k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 53).take 4 = ["צריכה", "לישב", "שבעה", "נקיים"]) ∧
    (d = 7 → 6 < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KnownMarriagesAbroad
