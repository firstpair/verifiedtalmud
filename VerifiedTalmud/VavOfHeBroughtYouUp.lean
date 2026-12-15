import VerifiedTalmud.Catalog
/-! 63a:16–17. The others say: were it not for the vav of “he’eluḵa”, the wicked of Israel would have deserved annihilation. The first flag marks the name of Heaven, the second something else joined to it. Whoever joins the two is uprooted from the world. -/
namespace Talmud.VavOfHeBroughtYouUp
open Catalog

def paragraph16 : List String := ["כתנאי", "אחרים", "אומרים", "אלמלא", "וי\"ו", "שבהעלוך", "נתחייבו", "רשעיהם", "של", "ישראל", "כלייה"]
def paragraph17 : List String := ["אמר", "לו", "ר\"ש", "בן", "יוחאי", "והלא", "כל", "המשתף", "שם", "שמים", "ודבר", "אחר", "נעקר", "מן", "העולם", "שנאמר", "(שמות", "כב,", "יט)", "בלתי", "לה'", "לבדו", "אלא", "מה", "תלמוד", "לומר", "(שמות", "לב,", "ד)", "אשר", "העלוך", "שאיוו", "אלוהות", "הרבה:"]

def words : List String := paragraph16 ++ paragraph17
abbrev annihilation (vavPresent wicked : Bool) : Bool := wicked && !vavPresent
abbrev uprooted (heaven other : Bool) : Bool := heaven && other

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["יוחאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["נתחייבו", "רשעיהם", "של", "ישראל", "כלייה"]) ∧
    (annihilation true true = false ∧ annihilation false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 10 = ["והלא", "כל", "המשתף", "שם", "שמים", "ודבר", "אחר", "נעקר", "מן", "העולם"]) ∧
    (uprooted h o = true ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.VavOfHeBroughtYouUp
