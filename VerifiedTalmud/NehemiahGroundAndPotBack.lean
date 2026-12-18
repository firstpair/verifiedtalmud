import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:4–5. The flags mark the two surfaces named in these paragraphs, the ground and the back of an earthenware vessel. Rav Huna’s report extends the ruling to the back of an earthenware vessel. The model covers only these two surfaces. -/
namespace Talmud.NehemiahGroundAndPotBack
open Catalog

def paragraph4 : List String := ["שלש", "שלבשו", "כו'", "שהיה", "ר'", "נחמיה", "כו'", "אמר", "רב", "מתנה", "מ\"ט", "דר'", "נחמיה", "דכתיב", "(ישעיהו", "ג,", "כו)", "ונקתה", "לארץ", "תשב", "כיון", "שישבה", "לארץ", "נקתה"]
def paragraph5 : List String := ["אמר", "רב", "הונא", "אמר", "רבי", "חנינא", "מטהר", "היה", "רבי", "נחמיה", "אפילו", "באחורי", "כלי", "חרס", "פשיטא"]

def words : List String := paragraph4 ++ paragraph5
abbrev clean (ground potBack : Bool) := ground || potBack

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 9).take 1 = ["מתנה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 5).take 1 = ["נחמיה"]) else
  if p = «rav-huna» then decide ((words.drop 26).take 1 = ["הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph4.drop 14).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-chanina-b-chama» then decide ((paragraph5.drop 4).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «isaiah» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-matenah» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 4 = ["כיון", "שישבה", "לארץ", "נקתה"]) ∧
    (clean true p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g p : Bool) :
    (participant «isaiah» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-matenah» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 30).take 8 = ["מטהר", "היה", "רבי", "נחמיה", "אפילו", "באחורי", "כלי", "חרס"]) ∧
    (clean g p = false ↔ g = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

end Talmud.NehemiahGroundAndPotBack
