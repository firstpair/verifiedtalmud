import VerifiedTalmud.Catalog
/-! 64b:1–2. Rabbi Eliezer at 64a:16 supplies the Shabbat alternative. Compare ordinary access to rods with the reciprocal arrangement when the fixed places may be full. Each group must finish and wait until dark. If all have finished by darkness, the common earliest departure is nightfall regardless of location. -/
namespace Talmud.SharedSupportAndTheThreeWaitingGroups
open Catalog

def paragraph1 : List String := ["שחל", "להיות", "בשבת", "מניח", "ידו", "על", "כתף", "חבירו", "ויד", "חבירו", "על", "כתיפו", "ותולה", "ומפשיט", "קרעו", "והוציא", "את", "אימוריו", "נתנו", "במגיס", "והקטירן", "על", "גבי", "המזבח"]
def paragraph2 : List String := ["יצתה", "כת", "הראשונה", "וישבה", "לה", "בהר", "הבית", "שניה", "בחיל", "והשלישית", "במקומה", "עומדת", "חשיכה", "יצאו", "וצלו", "את", "פסחיהן:"]

def words : List String := paragraph1 ++ paragraph2
def context64ap16 : List String := ["כיצד", "תולין", "ומפשיטין", "אונקליות", "של", "ברזל", "היו", "קבועים", "בכתלים", "ובעמודים", "שבהן", "תולין", "ומפשיטין", "כל", "מי", "שאין", "לו", "מקום", "לתלות", "ולהפשיט", "מקלות", "דקים", "וחלקים", "היו", "שם", "מניח", "על", "כתפו", "ועל", "כתף", "חבירו", "ותולה", "ומפשיט", "ר\"א", "אומר", "י\"ד"]
abbrev ready2015 (fixedPlace rods reciprocal : Bool) := fixedPlace || rods || reciprocal
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context64ap16.drop 33).take 1 = ["ר\"א"]) else
  false

theorem textualCase (f r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 12 = ["שחל", "להיות", "בשבת", "מניח", "ידו", "על", "כתף", "חבירו", "ויד", "חבירו", "על", "כתיפו"]) ∧
    (ready2015 f true false ≠ ready2015 f false r ↔ f = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence (a b c n t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 17 = ["יצתה", "כת", "הראשונה", "וישבה", "לה", "בהר", "הבית", "שניה", "בחיל", "והשלישית", "במקומה", "עומדת", "חשיכה", "יצאו", "וצלו", "את", "פסחיהן:"]) ∧
    (a ≤ n → b ≤ n → c ≤ n → ((a ≤ t ∧ b ≤ t ∧ c ≤ t ∧ n ≤ t) ↔ n ≤ t)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SharedSupportAndTheThreeWaitingGroups
