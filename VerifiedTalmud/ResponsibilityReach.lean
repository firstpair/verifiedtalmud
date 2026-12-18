import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54b:20. Rav and colleagues distinguish household, town and wider responsibility by capacity to protest.
MODEL: Model nested circles with an ordered reach and an actual protest extending through a possibly smaller circle. Screen only for omitted protest.
-/
namespace Talmud.ResponsibilityReach
open Catalog

def test (v : Person) (reach acted circle : Nat) := v=«rav» ∧ acted<circle ∧ circle≤reach

def attribution20 : List String := ["רב", "ורבי", "חנינא", "ור'", "יוחנן", "ורב", "חביבא", "מתנו", "בכוליה", "דסדר", "מועד", "כל", "כי", "האי", "זוגא", "חלופי", "רבי", "יוחנן", "ומעייל", "רבי", "יונתן", "כל", "מי", "שאפשר", "למחות", "לאנשי", "ביתו", "ולא", "מיחה", "נתפס", "על", "אנשי", "ביתו", "באנשי", "עירו", "נתפס", "על", "אנשי", "עירו", "בכל", "העולם", "כולו", "נתפס", "על", "כל", "העולם", "כולו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution20.drop 1).take 2 = ["ורבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution20.drop 3).take 2 = ["ור'", "יוחנן"]) else
  if p = «rav-haviva» then decide ((attribution20.drop 5).take 2 = ["ורב", "חביבא"]) else
  if p = «rabbi-yonatan» then decide ((attribution20.drop 19).take 2 = ["רבי", "יונתן"]) else
  false

abbrev roster (edited : Bool) := [«rav»,«rabbi-chanina-b-chama»,if edited then «rabbi-yonatan» else «rabbi-yochanan-b-napacha»,«rav-haviva»]

theorem criterion (r a : Nat) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-haviva» = true ∧
     participant «rabbi-yonatan» = true ∧
     (roster false).length = (roster true).length ∧
     (roster false)[2]? ≠ (roster true)[2]? ∧
     (roster false).Nodup ∧
     (roster true).Nodup) ∧
    ((∃ c, test «rav» r a c) ↔ a<r) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨c,_,x,y⟩
    omega
  · intro h
    exact ⟨r,rfl,by omega⟩

theorem boundary (r a c k : Nat) (h : test «rav» r a c) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-haviva» = true ∧
     participant «rabbi-yonatan» = true ∧
     (roster false).length = (roster true).length ∧
     (roster false)[2]? ≠ (roster true)[2]? ∧
     (roster false).Nodup ∧
     (roster true).Nodup) ∧
    (¬test «rav» r (a+k) c ↔ c-a≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ResponsibilityReach
