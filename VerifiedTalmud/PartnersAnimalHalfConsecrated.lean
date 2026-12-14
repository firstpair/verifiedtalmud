import VerifiedTalmud.Catalog
/-! 7a:16–17. The first flag marks that the animal is consecrated, the second that it was first consecrated only in part. Rabbi Yoḥanan: once consecrated in part, it is holy but is never offered. It effects substitution, and the substitute shares its status: holy and not offered (statement of Rabbi Yoḥanan, source 1). -/
namespace Talmud.PartnersAnimalHalfConsecrated
open Catalog

def paragraph16 : List String := ["הא", "לא", "דמיא", "אלא", "להא", "דאמר", "רבי", "יוחנן", "בהמה", "של", "שני", "שותפין", "הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"]
def paragraph17 : List String := ["ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"]

def words : List String := paragraph16 ++ paragraph17
abbrev offered (holy partialFirst : Bool) : Bool := holy && !partialFirst
abbrev substituteStatus (partialFirst : Bool) : Bool := offered true partialFirst
abbrev source (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 8 = ["הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"]) ∧
    (offered h p = true ↔ (h = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"]) ∧
    (substituteStatus true = false ∧ offered true false = true ∧ source «rabbi-yochanan-b-napacha» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersAnimalHalfConsecrated
