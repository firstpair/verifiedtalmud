import VerifiedTalmud.Catalog
/-! 37b:10. Each function returns whether she gives birth as a zava. Rav Hisda and Rabbi Hanina at 37b:11 agree on the mishna’s case, where the labor pains paused for a day while the bleeding continued. The question at 37b:11 concerns a pause in both pain and bleeding. Rav Hisda treats her as impure and Rabbi Hanina as pure. -/
namespace Talmud.LaborPainsAndThePause
open Catalog

def words : List String := ["קשתה", "שלשה", "ימים", "וכו'"]

def context37bp11 : List String := ["איבעיא", "להו", "שפתה", "מזה", "ומזה", "מהו", "רב", "חסדא", "אמר", "טמאה", "רבי", "חנינא", "אמר", "טהורה"]
abbrev hisda2151 (bled painContinued _flowContinued : Bool) := bled && !painContinued
abbrev hanina2151 (bled painContinued flowContinued : Bool) := bled && !painContinued && flowContinued
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context37bp11.drop 6).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context37bp11.drop 10).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["קשתה", "שלשה", "ימים", "וכו'"]) ∧
    (hisda2151 b false true = hanina2151 b false true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b p f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["קשתה", "שלשה", "ימים", "וכו'"]) ∧
    (hisda2151 b p f ≠ hanina2151 b p f ↔ b = true ∧ p = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases f <;> decide

end Talmud.LaborPainsAndThePause
