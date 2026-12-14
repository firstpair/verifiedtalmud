import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52b:5–6. The first flag marks the relatives’ complaint about Amram the dyer. Rav Naḥman explains the clothing as serving the orphans’ interests. The second flag marks proven waste of the estate, as in the ruling Rav Huna reports in Rav’s name. -/
namespace Talmud.GuardianWhoDresses
open Catalog

def paragraph5 : List String := ["עמרם", "צבעא", "אפוטרופא", "דיתמי", "הוה", "אתו", "קרובים", "לקמיה", "דרב", "נחמן", "אמרי", "ליה", "קא", "לביש", "ומכסי", "מיתמי", "אמר", "להו", "כי", "היכי", "דלישתמען", "מיליה"]
def paragraph6 : List String := ["קאכיל", "ושתי", "מדידהו", "ולא", "אמוד", "אימור", "מציאה", "אשכח", "והא", "קא", "מפסיד", "אמר", "להו", "אייתו", "לי", "סהדי", "דמפסיד", "ואיסלקיניה", "דאמר", "רב", "הונא", "חברין", "משמיה", "דרב", "אפוטרופוס", "דמפסיד", "מסלקינן", "ליה", "דאיתמר", "אפוטרופא", "דמפסיד", "רב", "הונא", "אמר", "רב", "מסלקינן", "ליה", "דבי", "רבי", "שילא", "אמרי", "לא", "מסלקינן", "ליה", "והלכתא", "מסלקינן", "ליה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev grounds (_dressesWell wastes : Bool) := wastes

def inPassage (p : Person) : Bool :=
  if p = «amram-the-dyer» then decide ((words.drop 0).take 2 = ["עמרם", "צבעא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 42).take 2 = ["הונא", "חברין"]) else
  if p = «rav» then decide ((words.drop 44).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «amram-the-dyer» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["קא", "לביש", "ומכסי", "מיתמי"] ∧
     (words.drop 18).take 4 = ["כי", "היכי", "דלישתמען", "מיליה"]) ∧
    (grounds d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d w : Bool) :
    (inPassage «amram-the-dyer» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 46).take 4 = ["אפוטרופוס", "דמפסיד", "מסלקינן", "ליה"] ∧
     (words.drop 66).take 3 = ["והלכתא", "מסלקינן", "ליה:"]) ∧
    (grounds d w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.GuardianWhoDresses
