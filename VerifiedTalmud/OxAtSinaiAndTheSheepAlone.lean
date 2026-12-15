import VerifiedTalmud.Catalog
/-! 4a:8–11. Compare the Sages’ reading of the three names with the hypothetical wider scope. Permission refers only to the prohibition on fat. The Sages counter the inference of separate liabilities by exhibiting a possible restriction to sheep alone. -/
namespace Talmud.OxAtSinaiAndTheSheepAlone
open Catalog

def paragraph8 : List String := ["ורבנן", "סברי", "אי", "כתב", "רחמנא", "כל", "חלב", "שור", "ה\"א", "נילף", "שור", "שור", "מסיני"]
def paragraph9 : List String := ["מה", "גבי", "סיני", "חיה", "ועוף", "כיוצא", "בהן", "אף", "גבי", "אכילה", "חיה", "ועוף", "כיוצא", "בהן", "להכי", "כתב", "רחמנא", "שור", "וכשב", "ועז", "למימרא", "דהני", "דאסור", "אבל", "חיה", "ועוף", "שרי"]
def paragraph10 : List String := ["שפיר", "קא\"ל", "אלא", "היינו", "טעמא", "דקסבר", "נכתוב", "כל", "חלב", "כשב", "לא", "תאכלו", "א\"נ", "כל", "חלב", "עז", "לא", "תאכלו", "שור", "וכשב", "ועז", "למה", "לי", "ש\"מ", "לחלק"]
def paragraph11 : List String := ["ורבנן", "סברי", "אי", "כתב", "כל", "חלב", "כשב", "ה\"א", "חלב", "כשב", "אסור", "ושור", "ועז", "שרי", "וכ\"ת", "מאי", "אולמיה", "דכשב", "משום", "דנתרבה", "באליה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
inductive Kind where | ox | sheep | goat | wild | bird deriving DecidableEq
open Kind
abbrev listed (k : Kind) := k = ox ∨ k = sheep ∨ k = goat
abbrev broad (k : Kind) := listed k ∨ k = wild ∨ k = bird

theorem textualCase (k : Kind) :
    ((words.drop 9).take 4 = ["נילף", "שור", "שור", "מסיני"] ∧
     (words.drop 27).take 13 = ["להכי", "כתב", "רחמנא", "שור", "וכשב", "ועז", "למימרא", "דהני", "דאסור", "אבל", "חיה", "ועוף", "שרי"]) ∧
    ((broad k ∧ ¬ listed k) ↔ k = wild ∨ k = bird) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Kind) :
    ((words.drop 58).take 7 = ["שור", "וכשב", "ועז", "למה", "לי", "ש\"מ", "לחלק"] ∧
     (words.drop 72).take 7 = ["ה\"א", "חלב", "כשב", "אסור", "ושור", "ועז", "שרי"]) ∧
    ((listed k ∧ k ≠ sheep) ↔ k = ox ∨ k = goat) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.OxAtSinaiAndTheSheepAlone
