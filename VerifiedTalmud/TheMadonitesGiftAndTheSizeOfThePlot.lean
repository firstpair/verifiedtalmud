import VerifiedTalmud.Catalog
/-! 26b:3–4. Assume disjoint footprints of positive integral size. This is an illustrative lower bound for the objection. Hardness supplies no size cap. Exhibit a sufficient area for any two footprints in the model without deciding whether gathering is required. -/
namespace Talmud.TheMadonitesGiftAndTheSizeOfThePlot
open Catalog

def paragraph3 : List String := ["ת\"ש", "אמר", "ר'", "אלעזר", "מעשה", "במדוני", "אחד", "שהיה", "בירושלים", "שהיו", "לו", "מטלטלין", "הרבה", "וביקש", "ליתנם", "במתנה", "אמרו", "לו", "אין", "לו", "תקנה", "עד", "שיקנם", "על", "גבי", "קרקע", "מה", "עשה", "הלך", "ולקח", "בית", "סלע", "סמוך", "לירושלים", "ואמר", "צפוני", "זה", "לפלוני", "ועמו", "מאה", "צאן", "ומאה", "חביות", "ומת", "וקיימו", "את", "דבריו"]
def paragraph4 : List String := ["ואי", "אמרת", "בעינן", "צבורים", "בה", "בית", "סלע", "למאי", "חזי", "מי", "סברת", "בית", "סלע", "סלע", "ממש", "מאי", "סלע", "דנפיש", "טובא", "ואמאי", "קרו", "ליה", "סלע", "דקשי", "כסלע"]

def words : List String := paragraph3 ++ paragraph4
abbrev needed59 (sheep barrel : Nat) := 100*sheep + 100*barrel
abbrev fits59 (area sheep barrel : Nat) := needed59 sheep barrel ≤ area

theorem textualCase (a s b : Nat) :
    ((words.drop 35).take 8 = ["צפוני", "זה", "לפלוני", "ועמו", "מאה", "צאן", "ומאה", "חביות"] ∧
     (words.drop 47).take 9 = ["ואי", "אמרת", "בעינן", "צבורים", "בה", "בית", "סלע", "למאי", "חזי"]) ∧
    (0 < s → 0 < b → fits59 a s b → 200 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold fits59 needed59
  omega

theorem consequence (s b d : Nat) :
    ((words.drop 56).take 10 = ["מי", "סברת", "בית", "סלע", "סלע", "ממש", "מאי", "סלע", "דנפיש", "טובא"] ∧
     (words.drop 70).take 2 = ["דקשי", "כסלע"]) ∧
    (fits59 (100*(s+b)+d) s b) := by
  refine ⟨by decide, ?_⟩
  unfold fits59 needed59
  omega

end Talmud.TheMadonitesGiftAndTheSizeOfThePlot
