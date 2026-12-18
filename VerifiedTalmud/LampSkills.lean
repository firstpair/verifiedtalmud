import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampSkills
open Catalog
set_option autoImplicit false

def illumination (p : Person) (s c : Prop) := p=«shmuel-(amora)» ∧ s ∨ p=«rabbi-yochanan-b-napacha» ∧ c

def attribution11 : List String := ["אֵין", "מְבָרְכִין", "עַל", "הַנֵּר", "עַד", "שֶׁיְּאוּתוּ", "לְאוֹרוֹ.", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל", "כְּדֵי", "שֶׁיְּהוּ", "נָשִׁים", "טָווֹת", "לְאוֹרוֹ.", "אָמַר", "רִבִּי", "יוֹחָנָן", "כְּדֵי", "שֶׁתְּהֵא", "עֵינוֹ", "רוֹאָה", "מַה", "בְכוֹס", "וּמַה", "בַּקְּעָרָה.", "אָמַר", "רַב", "חִינְנָא", "כְּדֵי", "שֶׁיְּהֵא", "יוֹדֵעַ", "לְהַבְחִין", "בֵּין", "מַטְבֵּעַ", "לְמַטְבֵּעַ."]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 7).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rav-hinena-lamp» then decide ((attribution11.drop 28).take 2 = ["רַב", "חִינְנָא"]) else
  false

theorem divergence (s c : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hinena-lamp» = true) ∧
    ((¬(illumination «shmuel-(amora)» s c ↔ illumination «rabbi-yochanan-b-napacha» s c)) ↔ s ∧ ¬c ∨ c ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold illumination at *
  grind

theorem ordered (s c : Prop) (h : s → c) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hinena-lamp» = true) ∧
    ((illumination «shmuel-(amora)» s c → illumination «rabbi-yochanan-b-napacha» s c) ∧ (¬illumination «rabbi-yochanan-b-napacha» s c → ¬illumination «shmuel-(amora)» s c)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold illumination at *
  grind

end Talmud.LampSkills
