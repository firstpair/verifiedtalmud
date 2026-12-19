import VerifiedTalmud.Catalog
/-! 78a:5–6. Rava locates the disputed case between two agreed examples. For the comparison in this argument both dying cases lack the cited anatomical sign. Only one involves prior human action. Use the passage’s example of a tereifa with severed vital structures. The two analogies agree at the endpoints and separate whenever the two features come apart. This is a comparison of the reasoning in the text. -/
namespace Talmud.CompetingComparisonsForOneDying
open Catalog

def paragraph5 : List String := ["מאן", "דמדמי", "ליה", "לטריפה", "מאי", "טעמא", "לא", "מדמי", "ליה", "לגוסס", "בידי", "שמים", "גוסס", "בידי", "שמים", "לא", "איתעביד", "ביה", "מעשה", "האי", "איתעביד", "ביה", "מעשה"]
def paragraph6 : List String := ["ומאן", "דמדמי", "ליה", "לגוסס", "בידי", "שמים", "מ\"ט", "לא", "מדמי", "ליה", "לטריפה", "טריפה", "מחתכי", "סימנים", "הא", "לא", "מחתכי", "סימנים"]

def words : List String := paragraph5 ++ paragraph6
def context78ap4 : List String := ["אמר", "רבא", "הכל", "מודים", "בהורג", "את", "הטריפה", "שהוא", "פטור", "בגוסס", "בידי", "שמים", "שהוא", "חייב", "לא", "נחלקו", "אלא", "בגוסס", "בידי", "אדם", "מר", "מדמי", "ליה", "לטריפה", "ומר", "מדמי", "ליה", "לגוסס", "בידי", "שמים"]
def likeTereifa (intervention severed byIntervention : Bool) :=
  if byIntervention then intervention else severed
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context78ap4.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (criterion : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 11 = ["גוסס", "בידי", "שמים", "לא", "איתעביד", "ביה", "מעשה", "האי", "איתעביד", "ביה", "מעשה"]) ∧
    (((context78ap4.drop 14).take 6 = ["לא", "נחלקו", "אלא", "בגוסס", "בידי", "אדם"]) ∧ (likeTereifa true false criterion ≠ likeTereifa false false criterion ↔ criterion = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases criterion <;> decide

theorem consequence (act sign : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 7 = ["טריפה", "מחתכי", "סימנים", "הא", "לא", "מחתכי", "סימנים"]) ∧
    (((context78ap4.drop 14).take 6 = ["לא", "נחלקו", "אלא", "בגוסס", "בידי", "אדם"]) ∧ (likeTereifa act sign true ≠ likeTereifa act sign false ↔ act ≠ sign)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases act <;> cases sign <;> decide

end Talmud.CompetingComparisonsForOneDying
