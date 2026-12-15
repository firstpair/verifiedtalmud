import VerifiedTalmud.Catalog
/-! 14b:13–15. The proposed rereading concerns ordinary cases with no known issue. Notification supplies a reason to refrain. Known concerns include an identified doubt. The closing answer attributes the whole to Shimon. His rule allows cooperation in the unflagged case while retaining abstention upon notice. -/
namespace Talmud.TheTwoSchoolsAndUnspecifiedCases
open Catalog

def paragraph13 : List String := ["ומ\"ש", "מן", "הודאי", "דאיסורא", "הוא", "ספק", "נמי", "איסורא", "הוא"]
def paragraph14 : List String := ["לא", "תימא", "מן", "הספק", "אלא", "אימא", "מן", "הסתם", "דמודעי", "להו", "ופרשי"]
def paragraph15 : List String := ["ומאי", "קמ\"ל", "דאהבה", "וריעות", "נוהגים", "זה", "בזה", "היינו", "רישא", "הא", "קמ\"ל", "דכולה", "ר\"ש", "היא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev refrain (known notified : Bool) := known || notified

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 11 = ["לא", "תימא", "מן", "הספק", "אלא", "אימא", "מן", "הסתם", "דמודעי", "להו", "ופרשי"]) ∧
    (refrain false n = n ∧ refrain true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 5 = ["דאהבה", "וריעות", "נוהגים", "זה", "בזה"] ∧
     (words.drop 29).take 5 = ["הא", "קמ\"ל", "דכולה", "ר\"ש", "היא"]) ∧
    (refrain k true = true ∧ refrain false false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheTwoSchoolsAndUnspecifiedCases
