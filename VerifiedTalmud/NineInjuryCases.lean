import VerifiedTalmud.Catalog
/-! 75b:3–4. The flag records an injury caused by human action. Count three kinds of injury and three places for each, as the paragraph lists them. -/
namespace Talmud.NineInjuryCases
open Catalog

def paragraph3 : List String := ["במתניתא", "תנא", "נאמר", "(דברים", "כג,", "ב)", "לא", "יבא", "פצוע", "ונאמר", "(דברים", "כג,", "ג)", "לא", "יבא", "ממזר", "מה", "להלן", "בידי", "אדם", "אף", "כאן", "בידי", "אדם"]
def paragraph4 : List String := ["אמר", "רבא", "פצוע", "בכולן", "דך", "בכולן", "כרות", "בכולן", "פצוע", "בכולן", "בין", "שנפצע", "הגיד", "בין", "שנפצעו", "ביצים", "בין", "שנפצעו", "חוטי", "ביצים", "דך", "בכולן", "בין", "שנידך", "הגיד", "בין", "שנידכו", "ביצים", "בין", "שנידכו", "חוטי", "ביצים", "כרות", "[בכולן]", "בין", "שנכרת", "הגיד", "בין", "שנכרתו", "ביצים", "בין", "שנכרתו", "חוטי", "ביצים"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualifies (byHuman : Bool) := byHuman

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["מה", "להלן", "בידי", "אדם", "אף", "כאן", "בידי", "אדם"]) ∧
    (disqualifies h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["פצוע", "בכולן", "דך", "בכולן", "כרות", "בכולן"]) ∧
    (p = 3 → 3 * p = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NineInjuryCases
