import VerifiedTalmud.Catalog
/-! 38a:16–17. Values are in perutot. Rabbi Yoḥanan says a peruta from all the kinds combines, so the oath is liable when the sum reaches one peruta even if no kind alone does. One of Rav Aḥa and Ravina counts only the three specific denials, the other also the general oath, giving four. Plain Rav Aḥa is the catalog entry for that name; plain Ravina is taken as ravina-(i). -/
namespace Talmud.PerutaFromWheatBarleyAndSpelt
open Catalog

def paragraph16 : List String := ["תן", "לי", "פקדון", "ותשומת", "יד", "גזל", "ואבידה", "שיש", "לי", "בידך", "כו':", "תן", "לי", "חטין", "ושעורין", "א\"ר", "יוחנן", "פרוטה", "מכולם", "מצטרפת"]
def paragraph17 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "אפרטי", "מיחייב", "אכללי", "לא", "מיחייב", "וחד", "אמר", "אכללי", "נמי", "מיחייב"]

def words : List String := paragraph16 ++ paragraph17
abbrev liable (wheat barley spelt : Nat) : Bool := 1 ≤ wheat + barley + spelt
abbrev offerings (specifics : Nat) (generalCounts : Bool) : Nat := specifics + (if generalCounts then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-aha» then decide ((words.drop 22).take 3 = ["רב", "אחא", "ורבינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 24).take 1 = ["ורבינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 17).take 3 = ["פרוטה", "מכולם", "מצטרפת"]) ∧
    (liable 0 1 0 = true ∧ liable 0 0 0 = false ∧ liable 1 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 12 = ["חד", "אמר", "אפרטי", "מיחייב", "אכללי", "לא", "מיחייב", "וחד", "אמר", "אכללי", "נמי", "מיחייב"]) ∧
    (offerings 3 false = 3 ∧ offerings 3 true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerutaFromWheatBarleyAndSpelt
