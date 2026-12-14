import VerifiedTalmud.Catalog
/-! 41b:2–3. Let o be the measures of an olive-bulk out of n in all. A majority means more than half. The flag records that the measures are written explicitly. The Gemara says they are not, so the verse is only a support. -/
namespace Talmud.MostMeasuresAreOlives
open Catalog

def paragraph2 : List String := ["ארץ", "זית", "שמן", "אמר", "ר'", "יוסי", "ברבי", "חנינא", "ארץ", "שכל", "שיעוריה", "כזיתים", "כל", "שיעוריה", "סלקא", "דעתך", "והא", "איכא", "הנך", "דאמרן", "אלא", "ארץ", "שרוב", "שיעוריה", "כזיתים"]
def paragraph3 : List String := ["דבש", "ככותבת", "הגסה", "ביום", "הכפורים", "ואידך", "הני", "שיעורין", "בהדיא", "מי", "כתיבי", "אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def words : List String := paragraph2 ++ paragraph3
abbrev described (most : Bool) := most

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (o n : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 21).take 4 = ["ארץ", "שרוב", "שיעוריה", "כזיתים"]) ∧
    (2*o > n → o ≤ n → 0 < o ∧ n - o < o) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 36).take 5 = ["אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (described w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MostMeasuresAreOlives
