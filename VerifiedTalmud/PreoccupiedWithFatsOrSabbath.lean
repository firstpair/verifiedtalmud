import VerifiedTalmud.Catalog
/-! 62b:11–13. The flag marks physical benefit, as with forbidden fat and forbidden relations. The flag marks planned labor; the Torah forbade only that. -/
namespace Talmud.PreoccupiedWithFatsOrSabbath
open Catalog

def paragraph11 : List String := ["מאי", "קושיא", "דלמא", "לעולם", "אימא", "לך", "רישא", "בעבודת", "כוכבים", "וסיפא", "בשאר", "מצות"]
def paragraph12 : List String := ["ושגג", "בלא", "מתכוין", "דקסבר", "רוק", "הוא", "ובולעו", "מה", "שאין", "כן", "בשבת", "דפטור", "שנתכוין", "להגביה", "את", "התלוש", "וחתך", "את", "המחובר", "פטור"]
def paragraph13 : List String := ["וכדרב", "נחמן", "אמר", "שמואל", "דאמר", "המתעסק", "בחלבים", "ובעריות", "חייב", "שכן", "נהנה", "המתעסק", "בשבת", "פטור", "מלאכת", "מחשבת", "אסרה", "תורה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev liable (benefited : Bool) := benefited
abbrev sabbathLiable (plannedLabor : Bool) := plannedLabor

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 2 = ["וכדרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 6 = ["המתעסק", "בחלבים", "ובעריות", "חייב", "שכן", "נהנה"]) ∧
    (liable b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 8 = ["שנתכוין", "להגביה", "את", "התלוש", "וחתך", "את", "המחובר", "פטור"]) ∧
    (sabbathLiable p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PreoccupiedWithFatsOrSabbath
