import VerifiedTalmud.Catalog
/-! 80b:9–10. The flags record whether the person ate and whether the eating was excessive, forced past satiety. “Who shall not be afflicted” excludes harmful eating, so only ordinary eating is liable. The number is the principal value of the teruma eaten. He repays the principal in every case; the added fifth is owed only for ordinary eating, since “if he eats” excludes harmful eating. For a principal of 25 the fifth is 5. -/
namespace Talmud.ExcessiveEatingExempt
open Catalog

def paragraph9 : List String := ["אמר", "ריש", "לקיש", "האוכל", "אכילה", "גסה", "ביוה\"כ", "פטור", "מ\"ט", "(ויקרא", "כג,", "כט)", "אשר", "לא", "תעונה", "כתיב", "פרט", "למזיק"]
def paragraph10 : List String := ["א\"ר", "ירמיה", "אמר", "ר\"ל", "זר", "שאכל", "תרומה", "אכילה", "גסה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש", "(ויקרא", "כב,", "יד)", "כי", "יאכל", "פרט", "למזיק", "אמר", "רבי", "ירמיה", "אמר", "רבי", "יוחנן", "זר"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableOnFast (ate excessive : Bool) := ate && !excessive
abbrev fifthOwed (principal : Nat) (excessive : Bool) : Nat := if excessive then 0 else principal / 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 42).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["האוכל", "אכילה", "גסה", "ביוה\"כ", "פטור"]) ∧
    (liableOnFast a e = true ↔ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence (p : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 12 = ["זר", "שאכל", "תרומה", "אכילה", "גסה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש"]) ∧
    (fifthOwed p true = 0 ∧ fifthOwed p false = p / 5 ∧ fifthOwed 25 false = 5) := by
  refine ⟨by decide, ?_⟩
  simp [fifthOwed]

end Talmud.ExcessiveEatingExempt
