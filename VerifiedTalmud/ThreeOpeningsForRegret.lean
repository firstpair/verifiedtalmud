import VerifiedTalmud.Catalog
/-! 21b:9. Opening 1 is present regret and opening 2 whether he wanted to vow at all. Rabbi Elazar beside Rabbi Asi and Rabbi Yoḥanan is taken as ben Pedat. Opening 3 is what she would have done had she known what the neighbours would say of her daughter. -/
namespace Talmud.ThreeOpeningsForRegret
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "אסי", "אמר", "ליה", "כדו", "תהית", "אמר", "ליה", "לא", "ושרייה", "ההוא", "דאתא", "לקמיה", "דרבי", "אלעזר", "אמר", "ליה", "בעית", "נדור", "אמר", "ליה", "אילו", "לא", "מרגזין", "לי", "לא", "בעינן", "כלום", "אמר", "ליה", "תהא", "כבעית", "ההיא", "איתתא", "דאדרתה", "לברתה", "אתאי", "לקמיה", "דרבי", "יוחנן", "אמר", "לה", "אילו", "הוה", "ידעת", "דאמרן", "מגירתיך", "עלה", "דברתך"]

abbrev opening (p : Person) : Nat := if p = «rabbi-assi» then 1 else if p = «rabbi-elazar-b-pedat» then 2 else if p = «rabbi-yochanan-b-napacha» then 3 else 0
abbrev released (regretsNow wantedVow : Bool) := regretsNow || !wantedVow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 3).take 2 = ["דרבי", "אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 2 = ["דרבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["כדו", "תהית", "אמר", "ליה", "לא", "ושרייה"] ∧
     (words.drop 20).take 2 = ["בעית", "נדור"]) ∧
    (opening «rabbi-assi» = 1 ∧ opening «rabbi-elazar-b-pedat» = 2 ∧ released true w = true ∧ released false false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 7 = ["אילו", "הוה", "ידעת", "דאמרן", "מגירתיך", "עלה", "דברתך"]) ∧
    (opening «rabbi-yochanan-b-napacha» = 3 ∧ opening «rabbi-yochanan-b-napacha» ≠ opening «rabbi-assi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOpeningsForRegret
