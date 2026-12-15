import VerifiedTalmud.Catalog
/-! 97a:4. The verse in Ezekiel begins with the altar and ends with the table. The model returns what atones in each period. Rabbi Yoḥanan and Rabbi Elazar (rabbi-elazar-b-pedat, his Amoraic colleague) both say: while the Temple stood the altar atoned; now a person’s table atones for him. The flag marks the Temple standing. -/
namespace Talmud.YourTableAtonesNow
open Catalog

def words : List String := ["פתח", "במזבח", "וסיים", "בשולחן", "ר'", "יוחנן", "ור'", "אלעזר", "דאמרי", "תרוייהו", "בזמן", "שבית", "המקדש", "קיים", "מזבח", "מכפר", "על", "אדם", "ועכשיו", "שאין", "בית", "המקדש", "קיים", "שולחנו", "של", "אדם", "מכפר", "עליו:"]

abbrev atones (templeStands : Bool) : String := if templeStands then "altar" else "table"
abbrev bothSay (p q : Person) (templeStands : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && decide (q = «rabbi-elazar-b-pedat») && !templeStands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["פתח", "במזבח", "וסיים", "בשולחן"]) ∧
    (atones true = "altar" ∧ atones false = "table") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 9 = ["ועכשיו", "שאין", "בית", "המקדש", "קיים", "שולחנו", "של", "אדם", "מכפר"]) ∧
    (bothSay «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t = !t ∧ atones (!bothSay «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» t) = atones t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YourTableAtonesNow
