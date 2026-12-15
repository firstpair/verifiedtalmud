import VerifiedTalmud.Catalog
/-! 20a:1–3. Under the answer, completed marriage gives ordinary wife status, eliminating the proposed additional halitza. Use the aligned reading of the two contexts. True denotes the later-born brother and false the husband after completed marriage. -/
namespace Talmud.DivorceAndTheLaterBornBrother
open Catalog

def paragraph1 : List String := ["שמגרשה", "בגט", "ומחזירה", "התם", "נמי", "לימא", "ויבמה", "עדיין", "יבומין", "הראשונים", "עליה", "ותיבעי", "חליצה"]
def paragraph2 : List String := ["שאני", "התם", "דאמר", "קרא", "(דברים", "כה,", "ה)", "ולקחה", "לו", "לאשה", "כיון", "שלקחה", "נעשית", "כאשתו", "לכל", "דבר", "אי", "הכי", "הכא", "נמי", "הא", "כתב", "רחמנא", "(דברים", "כה,", "ה)", "ויבמה"]
def paragraph3 : List String := ["ומה", "ראית", "מסתברא", "שדי", "היתירא", "אהיתירא", "ושדי", "איסורא", "אאיסורא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev residual (completed laterBrother : Bool) := !completed || laterBrother
abbrev needsRelease (ordinaryWife : Bool) := !ordinaryWife

theorem textualCase  :
    ((words.drop 0).take 3 = ["שמגרשה", "בגט", "ומחזירה"] ∧
     (words.drop 23).take 6 = ["כיון", "שלקחה", "נעשית", "כאשתו", "לכל", "דבר"]) ∧
    (needsRelease true = false ∧ needsRelease false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 43).take 6 = ["שדי", "היתירא", "אהיתירא", "ושדי", "איסורא", "אאיסורא"]) ∧
    (residual true b ≠ needsRelease true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DivorceAndTheLaterBornBrother
