import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2b:28–29. The first flag marks a warning given before two witnesses, the second whether the quarrel is with other men. Reish Lakish’s reading, between her and others, implies a warning given privately. When witnesses hear the warning everyone knows of it, so the quarrel is between husband and wife and not with other men. -/
namespace Talmud.JealousyBetweenWhom
open Catalog

def paragraph28 : List String := ["אמר", "ריש", "לקיש", "מה", "לשון", "קינוי", "דבר", "המטיל", "קנאה", "בינה", "לבין", "אחרים", "אלמא", "קסבר", "קינוי", "על", "פי", "עצמו", "וכולי", "עלמא", "לא", "ידעי", "דקני", "לה", "ואמרי", "מאי", "דקמא", "דקא", "בדלה", "ואתו", "למיעבד", "קנאה", "בהדה"]
def paragraph29 : List String := ["ורב", "יימר", "בר", "ר'", "שלמיא", "משמיה", "דאביי", "אמר", "דבר", "המטיל", "קנאה", "בינו", "לבינה", "אלמא", "קסבר", "קינוי", "על", "פי", "שנים", "עדים", "כולי", "עלמא", "ידעי", "דקני", "לה", "ואיהו", "הוא", "דאתי", "למיעבד", "קנאה", "בהדה"]

def words : List String := paragraph28 ++ paragraph29
abbrev quarrelWithOthers (byTwoWitnesses otherMen : Bool) : Bool := if byTwoWitnesses then !otherMen else otherMen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["אמר", "ריש", "לקיש", "מה"]) else
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 33).take 5 = ["ורב", "יימר", "בר", "ר'", "שלמיא"]) else
  if p = «abaye» then decide ((words.drop 38).take 2 = ["משמיה", "דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["דבר", "המטיל", "קנאה", "בינה", "לבין", "אחרים"]) ∧
    (quarrelWithOthers false true = true ∧ quarrelWithOthers false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 5 = ["דבר", "המטיל", "קנאה", "בינו", "לבינה"]) ∧
    (quarrelWithOthers true false = true ∧ quarrelWithOthers true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JealousyBetweenWhom
