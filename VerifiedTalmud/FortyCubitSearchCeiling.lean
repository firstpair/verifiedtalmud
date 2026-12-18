import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:3:8. The report of Yose in the name of Miasha bar Jeremiah sets a forty-cubit ceiling amid differing ten and twenty cubit sequences.
MODEL: Model only the reported ceiling with additive stretches of twenty and ten cubits. Assume nonoverlap for this arithmetic, without prescribing a search route.
-/
namespace Talmud.FortyCubitSearchCeiling
open Catalog

def test (a b : Nat) := 20*a+10*b≤40

def attribution8 : List String := ["עַד", "כַּמָּה", "מַטְרִיחִין", "עָלָיו.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "מִיָישָׁא", "בַּר", "יִרְמְיָה.", "עַד", "מ̇", "אַמָּה.", "בָּדַק", "עֶשְׂרִים", "וּמָצָא", "בּוֹדֵק", "עַד", "עֶשֶׂר.", "בָּדַק", "עֶשְׂרִים", "וּמָצָא", "בּוֹדֵק", "עַד", "עֶשֶׂר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בָּדַק", "עֶשֶׂר", "וּמָצָא", "בּוֹדֵק", "עַד", "עֶשֶׂר.", "בָּדַק", "עֶשֶׂר", "וּמָצָא", "בּוֹדֵק", "עַד", "עֶשֶׂר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution8.drop 4).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «miasha-bar-jeremiah» then decide ((attribution8.drop 7).take 4 = ["רִבִּי", "מִיָישָׁא", "בַּר", "יִרְמְיָה."]) else
  false

theorem criterion (a b : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «miasha-bar-jeremiah» = true) ∧
    ((test a b ↔ 2*a+b≤4) ∧ (test (a+1) b ↔ test a (b+2))) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (a b : Nat) (h : test a b) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «miasha-bar-jeremiah» = true) ∧
    ((¬test a (b+1) ↔ 2*a+b=4) ∧ (a=2 → b=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.FortyCubitSearchCeiling
