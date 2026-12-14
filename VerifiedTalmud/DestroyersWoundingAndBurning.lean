import VerifiedTalmud.Catalog
/-! 34b:17–18. The flag marks wounding or burning. Rabbi Yoḥanan rejects the exception. He is exempt because he is liable to death. -/
namespace Talmud.DestroyersWoundingAndBurning
open Catalog

def paragraph17 : List String := ["גמ׳", "תני", "רבי", "אבהו", "קמיה", "דרבי", "יוחנן", "כל", "המקלקלין", "פטורין", "חוץ", "מחובל", "ומבעיר", "א\"ל", "פוק", "תני", "לברא", "חובל", "ומבעיר", "אינה", "משנה", "ואם", "תימצי", "לומר", "משנה", "חובל", "בצריך", "לכלבו", "מבעיר", "בצריך", "לאפרו"]
def paragraph18 : List String := ["תנן", "שורו", "שהדליק", "את", "הגדיש", "בשבת", "חייב", "והוא", "שהדליק", "את", "הגדיש", "בשבת", "פטור", "וקתני", "הוא", "דומיא", "דשורו", "מה", "שורו", "דלא", "קבעי", "ליה"]

def words : List String := paragraph17 ++ paragraph18
abbrev exemptAsDestroyer (woundsOrBurns : Bool) := !woundsOrBurns
abbrev pays (capitalOffence : Bool) := !capitalOffence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["קמיה", "דרבי", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["כל", "המקלקלין", "פטורין", "חוץ", "מחובל", "ומבעיר"]) ∧
    (exemptAsDestroyer w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 6 = ["והוא", "שהדליק", "את", "הגדיש", "בשבת", "פטור"]) ∧
    (pays c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DestroyersWoundingAndBurning
