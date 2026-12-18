import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SecondLees
open Catalog
set_option autoImplicit false

def second (p : Person) (t f : Prop) := p=«rabbi-meir» ∧ ((f ↔ t))

def attribution10 : List String := ["שְׁמָרִים", "שֶׁל", "תְּרוּמָה", "הָרִאשׁוֹן", "וְהַשֵּׁינִי", "אָסוּר.", "וְהַשְּׁלִישִׁי", "מוּתָּר.", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בְּשֶׁנָּתַן", "לְתוֹכָן", "מַיִם.", "אֲבָל", "לֹא", "נָתַן", "לְתוֹכָן", "מַיִם", "אֲפִילוּ", "שְׁלִישִׁי", "אָסוּר.", "שְׁמָרִים", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "רִאשׁוֹן", "אָסוּר", "וְשֵׁנִי", "מוּתָּר.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "הַשֵּׁנִי", "בְּנוֹתֵן", "טַעַם.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק", "הַקּוֹדֶשׁ", "כְּמִיצוּוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 36).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((attribution10.drop 39).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק"]) else
  false

theorem compete (t f : Prop) (x : second «rabbi-meir» t f) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-yehotsadak» = true) ∧
    ((f ∧ t ↔ t) ∧ (¬f ↔ ¬t)) := by
  refine ⟨by decide, ?_⟩
  unfold second at *
  grind

theorem pair (t f u v : Prop) (x : second «rabbi-meir» t f) (y : second «rabbi-meir» u v) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-yehotsadak» = true) ∧
    ((f ↔ v) ↔ (t ↔ u)) := by
  refine ⟨by decide, ?_⟩
  unfold second at *
  grind

end Talmud.SecondLees
