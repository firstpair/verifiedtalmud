import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:18. Rav Aḥa bar Rav Avya asks Rav Ashi whether Rabbi Akiva’s combination rule generalizes. Outside the named cases it affects the test precisely when the forbidden part falls short but the sum attains the required measure. Rav Ashi treats nazirite and sin offering as a paired exception. Their measurements agree under both policies even when a third case with a positive permitted component separates the policies. -/
namespace Talmud.WhyTheMixedMeasureDoesNotGeneralize
open Catalog

def words : List String := ["א\"ל"]

def context44bp17 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "מדרבנן", "נשמע", "לרבי", "עקיבא", "מי", "לא", "אמרי", "רבנן", "משרת", "ליתן", "טעם", "כעיקר", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "לרבי", "עקיבא", "נמי", "משרת", "להיתר", "מצטרף", "לאיסור", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "כולה"]
def context45ap1 : List String := ["משום", "דהוה", "נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]
def counted (special general : Bool) (forbidden allowed : Nat) :=
  if special || general then forbidden + allowed else forbidden
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((context44bp17.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((context44bp17.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-akiva» then decide ((context44bp17.drop 10).take 2 = ["לרבי", "עקיבא"]) else
  false

theorem textualCase (x y n : Nat) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 1 = ["א\"ל"]) ∧
    (((context44bp17.drop 29).take 11 = ["משרת", "להיתר", "מצטרף", "לאיסור", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "כולה"] ∧ (context45ap1.drop 0).take 10 = ["משום", "דהוה", "נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]) ∧ ((counted false false x y < n ∧ n ≤ counted false true x y) ↔ x < n ∧ n ≤ x + y)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [counted]

theorem consequence (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 1 = ["א\"ל"]) ∧
    (((context44bp17.drop 29).take 11 = ["משרת", "להיתר", "מצטרף", "לאיסור", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "כולה"] ∧ (context45ap1.drop 0).take 10 = ["משום", "דהוה", "נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]) ∧ (counted true true a b = counted true false a b ∧ (counted false true a b ≠ counted false false a b ↔ 0 < b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [counted]
  omega

end Talmud.WhyTheMixedMeasureDoesNotGeneralize
