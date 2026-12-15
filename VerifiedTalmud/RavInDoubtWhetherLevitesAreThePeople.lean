import VerifiedTalmud.Catalog
/-! 131b:18–19. First flag: “He shall atone” is read as slaves; second: the Levites are listed apart from “the people of the assembly”. Where the verse is read as slaves, Levites are included in the people; where they are named apart, they are not. Flags: Rav holds with the first tanna; Rav holds with the second. He is uncertain between them, so neither flag is set and he gives no ruling. -/
namespace Talmud.RavInDoubtWhetherLevitesAreThePeople
open Catalog

def paragraph18 : List String := ["ותניא", "אידך", "יכפר", "אלו", "עבדים", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "איקרו", "עם", "ומר", "סבר", "לא", "איקרו", "עם"]
def paragraph19 : List String := ["ורב", "אי", "סבירא", "ליה", "כהאי", "תנא", "לימא", "ואי", "סבירא", "ליה", "כהאי", "תנא", "לימא", "מספקא", "ליה", "אי", "כהאי", "תנא", "אי", "כהאי", "תנא"]

def words : List String := paragraph18 ++ paragraph19
abbrev leviteIsPeople (yechaperSlaves namedApart : Bool) : Bool := yechaperSlaves && !namedApart
abbrev ravRules (followsFirst followsSecond : Bool) : Bool := followsFirst || followsSecond

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 18).take 1 = ["ורב"]) else
  false

theorem textualCase (n y : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["יכפר", "אלו", "עבדים"]) ∧
    (leviteIsPeople true false = true ∧ leviteIsPeople false n = false ∧ leviteIsPeople y true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases y <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 31).take 8 = ["מספקא", "ליה", "אי", "כהאי", "תנא", "אי", "כהאי", "תנא"]) ∧
    (ravRules false false = false ∧ ravRules a true = true ∧ ravRules true b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavInDoubtWhetherLevitesAreThePeople
