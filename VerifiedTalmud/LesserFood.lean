import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LesserFood
open Catalog
set_option autoImplicit false

def caseRule (p : Person) (d u r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d ∨ u → r))

def attribution5 : List String := ["מְנַיִין", "שֶׁסְּפֵק", "נְפָשׁוֹת", "דּוֹחֶה", "אֶת", "הַשַּׁבָּת.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַךְ", "אֶת", "שַׁבְּתוֹתַיי", "תִּשְׁמֹרוּ.", "מִיעוּט.", "אִית", "דְּבָעֵי", "מֵימַר.", "אָמְרָה", "תוֹרָה.", "חַלֵּל", "עָלָיו", "שַׁבָּת.", "והוּא", "יוֹשֵׁב", "וּמָשַׁמֵּר", "שַׁבָּתוֹת", "הַרְבֶּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution5.drop 6).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem doubt (d r : Prop) (x : caseRule «rabbi-yochanan-b-napacha» d True r) : (participant «rabbi-abahu» = true) ∧
    (r ∧ caseRule «rabbi-yochanan-b-napacha» (¬d) True r) := by
  refine ⟨by decide, ?_⟩
  unfold caseRule at *
  grind

theorem stronger (d u : Prop) : (participant «rabbi-abahu» = true) ∧
    (((d → False) ∧ ¬caseRule «rabbi-yochanan-b-napacha» d u False) ↔ ¬d ∧ u) := by
  refine ⟨by decide, ?_⟩
  unfold caseRule at *
  grind

end Talmud.LesserFood
