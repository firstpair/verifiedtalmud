import VerifiedTalmud.Catalog
/-! 41b:3–4. Compare acceptance after miscarriage with categorical rejection. A viable child removes the need for the rite. Assume observers could infer disqualification from priestly marriage after witnessing the rite. Waiting prevents that particular misunderstanding. -/
namespace Talmud.PregnancyAndPriestlyAnnouncement
open Catalog

def paragraph3 : List String := ["לימא", "תיהוי", "תיובתא", "דר\"י", "דאמר", "חליצת", "מעוברת", "שמה", "חליצה", "ולאו", "מי", "אותביניה", "לר'", "יוחנן", "חדא", "זימנא", "לימא", "מהא", "נמי", "תיהוי", "תיובתא"]
def paragraph4 : List String := ["לא", "הכא", "היינו", "טעמא", "שמא", "יהא", "ולד", "בן", "קיימא", "ונמצאת", "אתה", "מצריכה", "כרוז", "לכהונה"]

def words : List String := paragraph3 ++ paragraph4
abbrev effective (accept viable : Bool) := accept && !viable
abbrev announce (performed viable : Bool) := performed && viable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["חליצת", "מעוברת", "שמה", "חליצה"] ∧
     (words.drop 16).take 5 = ["לימא", "מהא", "נמי", "תיהוי", "תיובתא"]) ∧
    (effective true v ≠ effective false v ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 10 = ["שמא", "יהא", "ולד", "בן", "קיימא", "ונמצאת", "אתה", "מצריכה", "כרוז", "לכהונה"]) ∧
    (announce false v = false ∧ announce true v = !effective true v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PregnancyAndPriestlyAnnouncement
