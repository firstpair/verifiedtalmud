import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourRows
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 3:3:5.
MODELING: Assume Lakish’s four rows in an open field. Outer means treating both outside rows as beds. Inner denotes Zeira’s three within six qualification, without specifying its contested geometry. -/

def first (p : Person) (outer : Prop) := p=«rabbi-yochanan-b-napacha» ∧ outer

def second (p : Person) (inner : Prop) := p=«rav-zera» ∧ inner

def attribution5 : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "מוּתָּר", "לְהַבְקִיעַ", "אַרְבַּע", "שׁוּרוֹת", "בְּבִקְעָה.", "אָמַר", "רִבִּי", "יוֹחָנָן", "וּבִלְבַד", "שֶׁיְּהוּ", "שְׁתֵּי", "שׁוּרוֹת", "הַחִיצוֹנוֹת", "נִידּוֹנוֹת", "כַּעֲרוּגָה.", "אָמַר", "רִבִּי", "זְעִירָא", "וּבִלְבַד", "שְׁלֹשָׁה", "בְּתוֹךְ", "שִׁשָּׁה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem combinedLimit (outer : Prop) (inner : Prop) : (participant «rabbi-shimon-b-lakish» = true) ∧
    (first «rabbi-yochanan-b-napacha» outer ∧ ¬(first «rabbi-yochanan-b-napacha» outer ∧ second «rav-zera» inner) ↔ outer ∧ ¬inner) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem independentReadings (outer : Prop) (inner : Prop) : (participant «rabbi-shimon-b-lakish» = true) ∧
    (¬(first «rabbi-yochanan-b-napacha» outer ↔ second «rav-zera» inner) ↔ (outer ∨ inner) ∧ ¬(outer ∧ inner)) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

end Talmud.FourRows
