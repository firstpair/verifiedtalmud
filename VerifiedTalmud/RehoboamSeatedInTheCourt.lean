import VerifiedTalmud.Catalog
/-! 101b:14. With Rehoboam seated, the speaker fears being judged rebellious if seated or subordinate if standing. Those predictions leave no choice that avoids both risks. Within the two contemplated postures the speaker never incurs both predicted judgments at once. This models his reasoning about observers. -/
namespace Talmud.RehoboamSeatedInTheCourt
open Catalog

def words : List String := ["אמר", "גמירי", "דאין", "ישיבה", "בעזרה", "אלא", "למלכי", "בית", "יהודה", "בלבד", "כיון", "דחזו", "ליה", "לרחבעם", "דיתיב", "ואנא", "קאימנא", "סברי", "הא", "מלכא", "והא", "עבדא", "ואי", "יתיבנא", "מורד", "במלכות", "הואי", "וקטלין", "לי", "ואזלו", "בתריה", "מיד", "(מלכים", "א", "יב,", "כח)", "ויועץ", "המלך", "ויעש", "שני", "עגלי", "זהב", "ויאמר", "אליהם", "רב", "לכם", "מעלות", "ירושלים", "הנה", "אלהיך", "ישראל", "אשר", "העלוך", "מארץ", "מצרים", "וישם", "את", "האחד", "בבית", "אל", "ואת", "האחד", "נתן", "בדן"]

def dilemma (sits : Bool) := (sits, !sits)

def inPassage (p : Person) : Bool :=
  if p = «rehoboam» then decide ((words.drop 13).take 1 = ["לרחבעם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rehoboam» = true ∧
     (words.drop 10).take 12 = ["כיון", "דחזו", "ליה", "לרחבעם", "דיתיב", "ואנא", "קאימנא", "סברי", "הא", "מלכא", "והא", "עבדא"] ∧
     (words.drop 22).take 5 = ["ואי", "יתיבנא", "מורד", "במלכות", "הואי"]) ∧
    (dilemma s ≠ (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rehoboam» = true ∧
     (words.drop 2).take 8 = ["דאין", "ישיבה", "בעזרה", "אלא", "למלכי", "בית", "יהודה", "בלבד"] ∧
     (words.drop 22).take 5 = ["ואי", "יתיבנא", "מורד", "במלכות", "הואי"]) ∧
    (dilemma s ≠ (true,true) ∧ (dilemma s).1 ≠ (dilemma s).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RehoboamSeatedInTheCourt
