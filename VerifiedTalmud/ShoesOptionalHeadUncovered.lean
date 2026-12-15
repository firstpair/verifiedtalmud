import VerifiedTalmud.Catalog
/-! 24a:6–7. Practices are 0 uncovering the head, 1 wearing shoes; the flag marks Rav’s view. Shmuel lists uncovering the head as obligatory; Rav says it too is optional. Wearing shoes is optional for Shmuel as for Rav, and the Gemara asks why Shmuel distinguishes it from the head. -/
namespace Talmud.ShoesOptionalHeadUncovered
open Catalog

def paragraph6 : List String := ["פריעת", "הראש", "חזרת", "קרע", "לאחוריו", "זקיפת", "המטה", "חובה", "נעילת", "הסנדל", "תשמיש", "המטה", "רחיצת", "ידים", "ורגלים", "בחמין", "ערבית", "רשות", "ורב", "אמר", "אף", "פריעת", "הראש", "רשות"]
def paragraph7 : List String := ["ושמואל", "מאי", "שנא", "נעילת", "הסנדל", "דרשות", "דלאו", "כולי", "עלמא", "עבידי", "דסיימי", "מסאנייהו", "פריעת", "הראש", "נמי", "לאו", "כולי", "עלמא", "עבידי", "דמגלו", "רישייהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev optionalOnShabbat (practice : Nat) (ravView : Bool) : Bool := practice == 1 || (practice == 0 && ravView)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 18).take 2 = ["ורב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 6 = ["ורב", "אמר", "אף", "פריעת", "הראש", "רשות"]) ∧
    (optionalOnShabbat 0 true = true ∧ optionalOnShabbat 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["ושמואל", "מאי", "שנא", "נעילת", "הסנדל", "דרשות"]) ∧
    (optionalOnShabbat 1 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShoesOptionalHeadUncovered
