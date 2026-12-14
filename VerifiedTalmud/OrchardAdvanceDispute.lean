import VerifiedTalmud.Catalog
/-! 73a:7–10. A true flag marks a real risk of loss in the orchard. Shmuel permits because of that risk. A true flag marks heavy potential loss, as with oxen. Rava’s advice to the field guards is quoted from the last paragraph and not modeled. -/
namespace Talmud.OrchardAdvanceDispute
open Catalog

def paragraph7 : List String := ["פרדיסא", "רב", "אסר", "ושמואל", "שרי", "רב", "אסר", "כיון", "דלקמיה", "שויא", "טפי", "מיתחזי", "כי", "אגר", "נטר", "ליה", "ושמואל", "שרי", "כיון", "דהוי", "ביה", "תיוהא", "לא", "מיחזי", "כי", "אגר", "נטר", "ליה"]
def paragraph8 : List String := ["אמר", "רב", "שימי", "בר", "חייא", "ומודי", "רב", "בתורי", "דנפיש", "פסידייהו"]
def paragraph9 : List String := ["אמר", "להו", "שמואל", "להנהו", "דשבשי", "שבשא", "הפוכו", "בארעא", "כי", "היכי", "דקני", "לכו", "גופא", "דארעא", "ואי", "לא", "הויא", "לכו", "כהלואה", "ואסור"]
def paragraph10 : List String := ["אמר", "להו", "רבא", "להנהו", "דמנטרי", "באגי", "פוקו", "הפוכו", "בבי", "דרי", "כי", "היכי", "דלא", "תשתלם", "שכירות", "דידכו", "עד", "ההיא", "שעתא", "דשכירות", "אינה", "משתלמת", "אלא", "בסוף", "וההיא", "שעתא", "אוזולי", "דקא", "מוזלי", "גבייכו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev looksLikeInterest (risk : Bool) := !risk
abbrev ravForbids (heavyLoss : Bool) := !heavyLoss

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "אסר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["ושמואל", "שרי"]) else
  if p = «rava» then decide ((words.drop 60).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["רב", "אסר", "ושמואל", "שרי"] ∧
     (words.drop 18).take 10 = ["כיון", "דהוי", "ביה", "תיוהא", "לא", "מיחזי", "כי", "אגר", "נטר", "ליה"]) ∧
    (looksLikeInterest r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["ומודי", "רב", "בתורי", "דנפיש", "פסידייהו"] ∧
     (words.drop 77).take 5 = ["דשכירות", "אינה", "משתלמת", "אלא", "בסוף"]) ∧
    (ravForbids h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OrchardAdvanceDispute
