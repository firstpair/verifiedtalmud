import VerifiedTalmud.Catalog
/-! 28a:15, 28a:16. Treat Rabbi Akiva’s explanation as a comparison of the order of mention and the announced order. Distinct positions in reverse order cannot be identified by a single order-preserving correspondence. Represent the two suggested possessive forms as restricting the application to her or to the other man. Only the unmarked pair can support both the notice and the second referent in the final reply. -/
namespace Talmud.TwoUsesOfTheUnmarkedForm
open Catalog

def paragraph15 : List String := ["ואידך", "ההוא", "דמודע", "לה", "כהן", "דבטן", "ברישא", "והדר", "ירך", "שלא", "להוציא", "לעז", "על", "המים", "המרים"]
def paragraph16 : List String := ["ואידך", "א\"כ", "לכתוב", "קרא", "בטנה", "ויריכה", "מאי", "בטן", "וירך", "ש\"מ", "לבועל"]
def context28ap8 : List String := ["הלכך", "לרבי", "עקיבא", "שיתא", "קראי", "כתיבי"]
def context28ap12 : List String := ["ורבי", "תלתא", "קראי", "כתיבי", "חד", "לצואה", "וחד", "לעשייה", "וחד", "לידיעה"]
def context28ap14 : List String := ["נפקא", "ליה", "מדתני'", "(במדבר", "ה,", "כב)", "לצבות", "בטן", "ולנפיל", "ירך", "בטנו", "ויריכו", "של", "בועל", "אתה", "אומר", "בטנו", "ויריכו", "של", "בועל", "או", "אינו", "אלא", "בטנה", "ויריכה", "של", "נבעלת", "כשהוא", "אומר", "וצבתה", "בטנה", "ונפלה", "יריכה", "הרי", "בטנה", "ויריכה", "של", "נבעלת", "אמור", "ומה", "אני", "מקיים", "לצבות", "בטן", "ולנפיל", "ירך", "בטנו", "ויריכו", "של", "בועל"]
def context28ap17 : List String := ["ואימא", "כולי", "להכי", "הוא", "דאתא", "אם", "כן", "לכתוב", "בטנו", "ויריכו", "מאי", "בטן", "וירך", "ש\"מ", "תרתי"]
def words : List String := paragraph15 ++ paragraph16

inductive Wording where
  | hers | his | unmarked
  deriving DecidableEq
def permitsOrder (w : Wording) := w != .his
def permitsOther (w : Wording) := w != .hers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context28ap8.drop 1).take 2 = ["לרבי", "עקיבא"]) else
  if p = «rabi» then decide ((context28ap12.drop 0).take 1 = ["ורבי"]) else
  false

theorem noticeOfOrder (x y : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 7 = ["דמודע", "לה", "כהן", "דבטן", "ברישא", "והדר", "ירך"] ∧
     (words.drop 9).take 6 = ["שלא", "להוציא", "לעז", "על", "המים", "המרים"]) ∧
    (x < y → ¬(y ≤ x) ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem unmarkedNouns (w : Wording) :
    (inPassage «rabi» = true ∧
     (context28ap14.drop 10).take 4 = ["בטנו", "ויריכו", "של", "בועל"] ∧
     (context28ap17.drop 5).take 10 = ["אם", "כן", "לכתוב", "בטנו", "ויריכו", "מאי", "בטן", "וירך", "ש\"מ", "תרתי"] ∧
     (words.drop 16).take 5 = ["א\"כ", "לכתוב", "קרא", "בטנה", "ויריכה"] ∧
     (words.drop 21).take 5 = ["מאי", "בטן", "וירך", "ש\"מ", "לבועל"]) ∧
    ((permitsOrder w && permitsOther w) = true ↔ w = .unmarked) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoUsesOfTheUnmarkedForm
