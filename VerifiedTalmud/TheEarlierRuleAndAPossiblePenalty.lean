import VerifiedTalmud.Catalog
/-! 42b:9, 42b:17. Under the earlier arrangement the owner retains a real share. Payment on that basis is compatible with either treatment of merely formal title. Only its absence would distinguish the answers. In testing Rabbi Meir’s approach, hold the present parties fixed and vary the goring and the admission that can exempt from a penalty. This proves contingency and leaves the proposed transfer undecided. -/
namespace Talmud.TheEarlierRuleAndAPossiblePenalty
open Catalog

def paragraph9 : List String := ["לא", "כמשנה", "ראשונה"]
def paragraph17 : List String := ["איבעיא", "להו", "עבד", "שמכרו", "רבו", "לקנס", "מכור", "או", "אינו", "מכור"]
def context42bp18 : List String := ["תיבעי", "לר\"מ", "תיבעי", "לרבנן", "תיבעי", "לר\"מ", "עד", "כאן", "לא", "קאמר", "ר\"מ", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "אלא", "כגון", "פירות", "דקל", "דעבידי", "דאתו", "אבל", "הכא", "מי", "יימר", "דמינגח", "ואם", "תמצא", "לומר", "דמינגח", "ממאי", "דמשלם"]
def context42bp8 : List String := ["ת\"ש", "המית", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "נותן", "חצי", "קנס", "לרבו", "וחצי", "כופר", "ליורשיו", "מאי", "לאו", "כמשנה", "אחרונה"]
def context42ap16 : List String := ["נגחו", "שור", "יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו", "אלא", "מעתה", "יום", "של", "רבו", "ישא", "שפחה", "יום", "של", "עצמו", "ישא", "בת", "חורין", "איסורא", "לא", "קאמרינן"]
def context43ap1 : List String := ["דלמא", "מודה", "ומיפטר"]
def context43ap2 : List String := ["ותבעי", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "אלא", "כגון", "פירות", "דקל", "דהשתא", "מיהא", "ליתנהו", "אבל", "הכא", "הא", "קאי", "שור", "והא", "קאי", "עבד", "מאי"]
def words : List String := paragraph9 ++ paragraph17

def collects (practicalOwner recognizesTitle : Bool) := practicalOwner || recognizesTitle
def payment (gored admitted : Bool) := gored && !admitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context42bp18.drop 1).take 1 = ["לר\"מ"]) else
  false

theorem version (p r : Bool) :
    ((context42bp8.drop 8).take 7 = ["נותן", "חצי", "קנס", "לרבו", "וחצי", "כופר", "ליורשיו"] ∧
     (context42ap16.drop 2).take 4 = ["יום", "של", "רבו", "לרבו"] ∧
     (words.drop 0).take 3 = ["לא", "כמשנה", "ראשונה"]) ∧
    (collects true r = true ∧ (collects p true ≠ collects p false ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem contingency (g a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context42bp18.drop 25).take 3 = ["מי", "יימר", "דמינגח"] ∧
     (context43ap1.drop 0).take 3 = ["דלמא", "מודה", "ומיפטר"] ∧
     (context43ap2.drop 23).take 6 = ["הא", "קאי", "שור", "והא", "קאי", "עבד"] ∧
     (words.drop 5).take 8 = ["עבד", "שמכרו", "רבו", "לקנס", "מכור", "או", "אינו", "מכור"]) ∧
    ((payment g a = true ↔ g = true ∧ a = false) ∧ payment true true = payment false false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

end Talmud.TheEarlierRuleAndAPossiblePenalty
