import VerifiedTalmud.Catalog
/-! 19b:1–2. The first flag marks a Shabbat labor, the second that he derived pleasure. With forbidden fats and relations he is liable, since he enjoyed it. The Torah forbade only intended labor, so on Shabbat he is exempt whatever he enjoyed. -/
namespace Talmud.UnawareActOnShabbatExempt
open Catalog

def paragraph1 : List String := ["מתעסק", "דמאי", "אי", "דחלבים", "ועריות", "חייב", "דאמר", "רב", "נחמן", "אמר", "שמואל", "המתעסק", "בחלבים", "ועריות", "חייב", "שכן", "נהנה"]
def paragraph2 : List String := ["ואי", "מתעסק", "בשבת", "פטור", "מאי", "טעמא", "מלאכת", "מחשבת", "אסרה", "תורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (onShabbat derivedPleasure : Bool) : Bool := !onShabbat && derivedPleasure

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 5 = ["דאמר", "רב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["אמר", "שמואל", "המתעסק"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 6 = ["המתעסק", "בחלבים", "ועריות", "חייב", "שכן", "נהנה"]) ∧
    (liable false true = true ∧ (liable s p = true → p = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["מלאכת", "מחשבת", "אסרה", "תורה"]) ∧
    (liable true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UnawareActOnShabbatExempt
