import VerifiedTalmud.Catalog
/-! 63a:9–10. The first flag marks discovery before shaving, the second the view that shaving is indispensable. Rabbi Yoḥanan says it is Rabbi Eliezer. ר"א is read as Rabbi Eliezer, as the English has it, taken to be Rabbi Eliezer ben Hyrcanus. The arguments mark impurity within the term, knowledge within the term, and whether we follow the time of knowledge. He became impure within the term but learned of it after; following knowledge it counts as after the term, otherwise within. The question is left open. -/
namespace Talmud.ShavingIsIndispensable
open Catalog

def paragraph9 : List String := ["אם", "עד", "שלא", "גילח", "וכו':", "מאן", "תנא", "א\"ר", "יוחנן", "ר\"א", "היא", "דאמר", "תגלחת", "מעכבת"]
def paragraph10 : List String := ["בעי", "רמי", "בר", "חמא", "נטמא", "בתוך", "מלאת", "ונודע", "לו", "לאחר", "מלאת", "מהו", "בתר", "ידיעה", "אזלינן", "וידיעה", "אחר", "מלאת", "היא", "או", "לא", "ולמאי", "למיסתר"]

def words : List String := paragraph9 ++ paragraph10
abbrev deepImpurityNegates (beforeShaving shavingEssential : Bool) : Bool := beforeShaving && shavingEssential
abbrev countedInTerm (impureInTerm knownInTerm followKnowledge : Bool) : Bool := if followKnowledge then knownInTerm else impureInTerm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["ר\"א", "היא"]) else
  if p = «rami-b-hama» then decide ((words.drop 14).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 11).take 3 = ["דאמר", "תגלחת", "מעכבת"]) ∧
    (deepImpurityNegates true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 26).take 7 = ["בתר", "ידיעה", "אזלינן", "וידיעה", "אחר", "מלאת", "היא"]) ∧
    (countedInTerm true false true = false ∧ countedInTerm true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavingIsIndispensable
