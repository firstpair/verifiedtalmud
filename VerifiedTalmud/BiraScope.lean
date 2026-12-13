import VerifiedTalmud.Catalog
/-! 7:8:4. Two referents of bira on the Temple Mount. -/
namespace Talmud.BiraScope
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "מִגְדָּל", "הָיָה", "עוֹמֵד", "בְּהַר", "הַבַּיִת", "וְהָיָה", "קָרוּי", "בִּירָה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "כָּל", "הַר", "הַבָּיִת", "קָרוּי", "בִּירָה.", "לַעֲשׂוֹת", "הַכֹּל", "וְלִבְנוֹת", "הַבִּירָה", "אֲשֶׁר", "הֲכִינוֹתִי."]

def refers (p : Person) (tower : Bool) := p = «rabbi-shimon-b-lakish» ∨ (p = «rabbi-yochanan-b-napacha» ∧ tower = true)
theorem wording : (words.drop 9).take 2 = (words.drop 19).take 2 ∧
    refers «rabbi-yochanan-b-napacha» true ∧ refers «rabbi-shimon-b-lakish» true := by
  exact ⟨by decide, by simp [refers], by simp [refers]⟩
theorem difference (inTower : Bool) : (refers «rabbi-shimon-b-lakish» inTower ∧ ¬ refers «rabbi-yochanan-b-napacha» inTower) ↔ inTower = false := by
  have d : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [refers,d]

end Talmud.BiraScope
