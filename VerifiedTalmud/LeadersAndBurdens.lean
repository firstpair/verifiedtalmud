import VerifiedTalmud.Catalog
/-! 17a:17. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.LeadersAndBurdens
open Catalog

def words : List String := ["אלופינו", "מסובלים", "רב", "ושמואל", "ואמרי", "לה", "רבי", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "אלופינו", "בתורה", "ומסובלים", "במצות", "וחד", "אמר", "אלופינו", "בתורה", "ובמצות", "ומסובלים", "ביסורים"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 1 = ["אלעזר"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-elazar-b-pedat» = true ∧
    (words.drop 12).take 4 = ["אלופינו", "בתורה", "ומסובלים", "במצות"] ∧
    (words.drop 18).take 5 = ["אלופינו", "בתורה", "ובמצות", "ומסובלים", "ביסורים"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-elazar-b-pedat» = true ∧
    (words.drop 10).take 2 = ["חד", "אמר"] ∧
    (words.drop 16).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.LeadersAndBurdens
