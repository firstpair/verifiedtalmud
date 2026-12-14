import VerifiedTalmud.Catalog
/-! 25b:2–5. Compare unconditional recognition of entry into the space with recognition limited to material destined to settle. Model a hierarchy of possibilities, without deciding the question. Hold the answer to the first question fixed. The eventual-rest condition can affect the second answer only when recognition is not unconditional. -/
namespace Talmud.AssiVesselAirspace
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "רבי", "אסי", "מרבי", "יוחנן", "היה", "מקבל", "ונפחתו", "שולי", "מזרק", "עד", "שלא", "הגיע", "דם", "לאויר", "מהו", "אויר", "שאין", "סופו", "לנוח", "כמונח", "דמי", "או", "לא", "כמונח", "דמי"]
def paragraph3 : List String := ["אמר", "ליה", "תניתוה", "חבית", "שמונחת", "תחת", "הזינוק", "מים", "שבתוכה", "ושבחוצה", "לה", "פסולין", "צירף", "פיה", "לזינוק", "מים", "שבתוכה", "פסולין", "ושבחוצה", "לה", "כשירין"]
def paragraph4 : List String := ["האי", "מאי", "בעי", "מיניה", "אויר", "שאין", "סופו", "לנוח", "וקא", "פשט", "ליה", "אויר", "שסופו", "לנוח"]
def paragraph5 : List String := ["תרתי", "קא", "בעי", "מיניה", "אם", "תימצי", "לומר", "אויר", "שאין", "סופו", "לנוח", "לאו", "כמונח", "דמי", "אויר", "שסופו", "לנוח", "מאי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev settled (unconditional eventual willRest : Bool) := unconditional || (eventual && willRest)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 3).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (u e : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 10 = ["אויר", "שאין", "סופו", "לנוח", "כמונח", "דמי", "או", "לא", "כמונח", "דמי"] ∧
     (words.drop 76).take 4 = ["אויר", "שסופו", "לנוח", "מאי"]) ∧
    (settled u e false ≠ settled u e true ↔ u = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases e <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 4 = ["תרתי", "קא", "בעי", "מיניה"] ∧
     (words.drop 66).take 10 = ["אם", "תימצי", "לומר", "אויר", "שאין", "סופו", "לנוח", "לאו", "כמונח", "דמי"]) ∧
    (settled u true true ≠ settled u false true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AssiVesselAirspace
