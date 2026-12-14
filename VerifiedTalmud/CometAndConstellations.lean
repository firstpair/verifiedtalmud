import VerifiedTalmud.Catalog
/-! 58b:11–12. Let n count the paths and k those he knows. He excepts one. The flags record the presence of the heat of one constellation and the cold of the other. Each offsets the other. -/
namespace Talmud.CometAndConstellations
open Catalog

def paragraph11 : List String := ["על", "הזיקין:", "מאי", "זיקין", "אמר", "שמואל", "כוכבא", "דשביט", "ואמר", "שמואל", "נהירין", "לי", "שבילי", "דשמיא", "כשבילי", "דנהרדעא", "לבר", "מכוכבא", "דשביט", "דלא", "ידענא", "מאי", "ניהו", "וגמירי", "דלא", "עבר", "כסלא", "ואי", "עבר", "כסלא", "חרב", "עלמא", "והא", "קא", "חזינן", "דעבר", "זיויה", "הוא", "דעבר", "ומתחזי", "כדעבר", "איהו", "רב", "הונא", "ברי'", "דרב", "יהושע", "אמר", "וילון", "הוא", "דמקרע", "דמגלגל", "ומחזי", "נהורא", "דרקיעא", "רב", "אשי", "אמר", "כוכבא", "הוא", "דעקר", "מהאי", "גיסא", "דכסלא", "וחזי", "ליה", "חבריה", "מהך", "גיסא", "ומיבעית", "ומחזי", "כמאן", "דעבר"]
def paragraph12 : List String := ["שמואל", "רמי", "כתיב", "(איוב", "ט,", "ט)", "עושה", "עש", "כסיל", "וכימה", "וכתיב", "(עמוס", "ה,", "ח)", "עושה", "כימה", "וכסיל", "הא", "כיצד", "אלמלא", "חמה", "של", "כסיל", "לא", "נתקיים", "עולם", "מפני", "צינה", "של", "כימה", "ואלמלא", "צינה", "של", "כימה", "לא", "נתקיים", "עולם", "מפני", "חמה", "של", "כסיל"]

def words : List String := paragraph11 ++ paragraph12
abbrev endures (heat cold : Bool) := heat == cold

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["אמר", "שמואל", "כוכבא"]) else
  false

theorem textualCase (k n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 9 = ["נהירין", "לי", "שבילי", "דשמיא", "כשבילי", "דנהרדעא", "לבר", "מכוכבא", "דשביט"]) ∧
    (k + 1 = n → k = n - 1 ∧ k < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 92).take 11 = ["אלמלא", "חמה", "של", "כסיל", "לא", "נתקיים", "עולם", "מפני", "צינה", "של", "כימה"]) ∧
    (endures h c = true ↔ h = c) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.CometAndConstellations
