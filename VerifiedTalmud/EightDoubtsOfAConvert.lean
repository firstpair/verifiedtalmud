import VerifiedTalmud.Catalog
/-! 134a:16–18. A true flag marks a doubt about a prohibition and a false flag a monetary doubt. Count the two groups in the teaching cited from Rav Ḥisda and Rabbi Ḥiyya. -/
namespace Talmud.EightDoubtsOfAConvert
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "אביי", "והרי", "עיסה", "נעשית", "עד", "שלא", "נתגייר", "פטור", "מן", "החלה", "משנתגייר", "חייב", "ספק", "חייב"]
def paragraph17 : List String := ["אמר", "ליה", "ספק", "איסורא", "לחומרא", "ספק", "ממונא", "לקולא"]
def paragraph18 : List String := ["דאמר", "רב", "חסדא", "וכן", "תני", "ר'", "חייא", "שמונה", "ספקות", "נאמרו", "בגר", "ארבע", "לחיוב", "וארבע", "לפטור"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev strict (prohibition : Bool) := prohibition

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-chisda» then decide ((words.drop 26).take 1 = ["חסדא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 30).take 1 = ["חייא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 18).take 6 = ["ספק", "איסורא", "לחומרא", "ספק", "ממונא", "לקולא"]) ∧
    (strict p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 31).take 8 = ["שמונה", "ספקות", "נאמרו", "בגר", "ארבע", "לחיוב", "וארבע", "לפטור"]) ∧
    (a = 4 → b = 4 → a + b = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EightDoubtsOfAConvert
