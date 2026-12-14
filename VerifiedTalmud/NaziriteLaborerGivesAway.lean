import VerifiedTalmud.Catalog
/-! 92a:17–18. The first flag marks that the worker eats his own wages, the second that he is a nazirite. The nazirite is not heeded on any reading, for “go around the vineyard, nazirite”; so his case does not settle whether a worker eats his own. The flags are as above. An ordinary laborer is not heeded either; if he ate his own he could give it away, so his not being heeded means he eats by the Torah’s grant. The Gemara then suggests the baraita may mean a nazirite after all. -/
namespace Talmud.NaziriteLaborerGivesAway
open Catalog

def paragraph17 : List String := ["תא", "שמע", "נזיר", "שאמר", "תנו", "(לאשתו", "ובניו)", "אין", "שומעין", "לו", "ואי", "אמרת", "משלו", "הוא", "אוכל", "אמאי", "אין", "שומעין", "לו", "התם", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]
def paragraph18 : List String := ["תא", "שמע", "פועל", "שאמר", "תנו", "לאשתי", "ובני", "אין", "שומעין", "לו", "ואי", "אמרת", "משלו", "הוא", "אוכל", "אמאי", "אין", "שומעין", "לו", "מאי", "פועל", "נזיר", "והתניא", "נזיר", "והתניא", "פועל", "מידי", "גבי", "הדדי", "תניין"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayGiveAway (eatsOwn nazirite : Bool) := eatsOwn && !nazirite

theorem textualCase (e : Bool) :
    ((words.drop 19).take 11 = ["התם", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]) ∧
    (mayGiveAway e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 32).take 8 = ["פועל", "שאמר", "תנו", "לאשתי", "ובני", "אין", "שומעין", "לו"]) ∧
    (mayGiveAway true false = true ∧ (mayGiveAway e false = false → e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NaziriteLaborerGivesAway
