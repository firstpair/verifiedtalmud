import VerifiedTalmud.Catalog
/-! 48b:9–10. The second flag marks a letter from the West against the ruling. Rabbi Elazar is not identified. The second flag marks the partners, sharecroppers and others listed in the Mishnah. -/
namespace Talmud.JudgeWhoHadAlreadyRuled
open Catalog

def paragraph9 : List String := ["ההוא", "דיינא", "דעבד", "כרבי", "אלעזר", "הוה", "צורבא", "מרבנן", "במתיה", "אמר", "ליה", "אייתינה", "איגרתא", "ממערבא", "דלית", "הלכתא", "כרבי", "אלעזר", "אמר", "ליה", "לכי", "תייתי", "אתא", "לקמיה", "דרב", "חמא", "א\"ל", "האי", "דיינא", "דעבד", "כרבי", "אלעזר", "עבד:"]
def paragraph10 : List String := ["ואלו", "נשבעין:", "אטו", "בשופטני", "עסקינן", "הכי", "קאמר", "ואלו", "נשבעין", "שלא", "בטענת", "ברי", "אלא", "בטענת", "שמא", "השותפין", "והאריסין"]

def words : List String := paragraph9 ++ paragraph10
abbrev stands (ruled letterProduced : Bool) := ruled && !letterProduced
abbrev oath (certainClaim listed : Bool) := certainClaim || listed

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 24).take 2 = ["דרב", "חמא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 27).take 6 = ["האי", "דיינא", "דעבד", "כרבי", "אלעזר", "עבד:"]) ∧
    (stands r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 42).take 6 = ["שלא", "בטענת", "ברי", "אלא", "בטענת", "שמא"]) ∧
    (oath false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.JudgeWhoHadAlreadyRuled
