import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:3–4. The flags mark that the smooth sliver catches (moves roughly) and that it was moved from below upward. Abba Shaul’s test: if it catches, the embryo is male. The speaker is called Abba Shaul bar Nash or, in the alternate version, bar Remash. The test counts only when moved from below upward; roughness at the sides may be the walls of the womb. Plain Rav Naḥman is taken as Rav Naḥman bar Yaakov. -/
namespace Talmud.SliverTestOnlyFromBelow
open Catalog

def paragraph3 : List String := ["אבא", "שאול", "בר", "נש", "ואמרי", "לה", "אבא", "שאול", "בר", "רמש", "אומר", "מביא", "קיסם", "שראשו", "חלק", "ומנענע", "באותו", "מקום", "אם", "מסכסך", "בידוע", "שזכר", "הוא", "ואם", "לאו", "בידוע", "שנקבה", "היא"]
def paragraph4 : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "ל\"ש", "אלא", "מלמטה", "למעלה", "אבל", "מן", "הצדדין", "אימא", "כותלי", "בית", "הרחם", "נינהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev male (rough fromBelow : Bool) : Bool := rough && fromBelow

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 31).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «abba-shaul-bar-nash» then decide ((words.drop 0).take 10 = ["אבא", "שאול", "בר", "נש", "ואמרי", "לה", "אבא", "שאול", "בר", "רמש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abba-shaul-bar-nash» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 18).take 5 = ["אם", "מסכסך", "בידוע", "שזכר", "הוא"]) ∧
    (male true true = true ∧ male false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 38).take 8 = ["אבל", "מן", "הצדדין", "אימא", "כותלי", "בית", "הרחם", "נינהו"]) ∧
    (male r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SliverTestOnlyFromBelow
