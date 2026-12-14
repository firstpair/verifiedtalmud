import VerifiedTalmud.Catalog
/-! 78a:2–3. One excludes an animal of diverse kinds and the other an animal that resembles another species; the model counts the exclusions. The flags mark a case of sacrifices and an explicit verse excluding diverse kinds there. For sacrifices the verse is explicit, so Rava’s rule must serve another halakha. -/
namespace Talmud.SehExcludesDiverseKinds
open Catalog

def paragraph2 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "למעט", "הוא", "דאיצטריך", "תרי", "מיעוטי", "דאע\"ג", "דאימעט", "כלאים", "איצטריך", "למעוטי", "נדמה", "אלא", "אי", "אמרת", "לרבות", "תרי", "ריבויי", "למה", "השתא", "כלאים", "אירבי", "ליה", "נדמה", "מבעיא"]
def paragraph3 : List String := ["אלא", "הא", "דאמר", "רבא", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים", "למאי", "הלכתא", "אי", "לקדשים", "בהדיא", "כתיב", "בהו", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "פרט", "לכלאים"]

def words : List String := paragraph2 ++ paragraph3
abbrev exclusionsNeeded (kilayim lookalike : Bool) : Nat := (if kilayim then 1 else 0) + (if lookalike then 1 else 0)
abbrev needsRavasRule (sacrificial explicitVerse : Bool) := !(sacrificial && explicitVerse)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["איצטריך", "למעוטי", "נדמה"]) ∧
    (exclusionsNeeded true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 9 = ["כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים"]) ∧
    (needsRavasRule true true = false ∧ needsRavasRule false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SehExcludesDiverseKinds
