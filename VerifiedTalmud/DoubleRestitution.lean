import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubleRestitution
open Catalog
set_option autoImplicit false

def compensation (p : Person) (a b g r : Nat) := p=«rabbi-shimon-b-lakish» ∧ (g=a+b ∧ r=b)

def attribution12 : List String := ["אָכַל", "תְּרוּמַת", "חָבֵר", "מְשַׁלֵּם", "לְחָבֵר.", "תְּרוּמַת", "עַם", "הָאָרֶץ", "מְשַׁלֵּם", "לְעַם", "הָאָרֶץ.", "וְלֹא", "נִמְצָא", "מוֹסֵר", "טָהֳרוֹתָיו", "לְעַם", "הָאָרֶץ.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "נוֹתֵן", "שְׁתֵּיהֶן", "לְכֹהֵן", "חָבֵר", "וְנוֹטֵל", "דְּמֵי", "אַחַת", "מֵהֶן", "וְנוֹתֵן", "לְכֹהֵן", "עַם", "הָאָרֶץ.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "אָמַר", "קוֹמֵי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אַתְיָא", "כְּמָאן", "דְּאָמַר", "הַפְרָשָׁתוֹ", "מְקַדְּשָׁתוֹ.", "בְּרַם", "כְּמָאן", "דְּאָמַר", "מַתְּנָתוֹ", "מְקַדְּשָׁתוֹ", "בְּלֹא", "כֵן", "אֵינוֹ", "צָרִיךְ", "זְכִיָיה.", "אָמַר", "לָהֶן", "בִּמְזַכֶּה", "עַל", "יְדֵי", "אַחֵר."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution12.drop 32).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem net (a b g r : Nat) (h : compensation «rabbi-shimon-b-lakish» a b g r) : (participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    (g-r=a ∧ g≥r) := by
  refine ⟨by decide, ?_⟩
  unfold compensation at *
  grind

theorem uniqueness (a b g r k : Nat) (h : compensation «rabbi-shimon-b-lakish» a b g r) : (participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    ((a+k=g ↔ k=r) ∧ (r=0 ↔ g=a)) := by
  refine ⟨by decide, ?_⟩
  unfold compensation at *
  grind

end Talmud.DoubleRestitution
