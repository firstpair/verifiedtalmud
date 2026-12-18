import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MeritPostponement
open Catalog
set_option autoImplicit false

def delay (p : Person) (y : Nat) := p=«nebuchadnezzar» ∧ 12*y=12 ∨ p=«amnon» ∧ y=2 ∨ p=«ahab» ∧ y=3

def attribution3 : List String := ["יֵשׁ", "זְכוּת", "תּוֹלָה", "שָׁנָה", "אַחַת.", "יֵשׁ", "זְכוּת", "תּוֹלָה", "שְׁתֵּי", "שָׁנִים.", "יֵשׁ", "זְכוּת", "תּוֹלָה", "שָׁלֹשׁ", "שָׁנִים.", "יֵשׁ", "זְכוּת", "תּוֹלָה", "שָׁנָה", "אַחַת.", "מִנְּבוּכַדְנֶצַר.", "לִקְצַת", "יַרְחִין", "תְּרֵי", "עָשָׂר.", "יֵשׁ", "זְכוּת", "תּוֹלָה", "שְׁתֵּי", "שָׁנִים.", "מֵאַמְנוֹן.", "וַיְהִי", "לִשְׁנָתַיִם", "יָמִים.", "יֵשׁ", "זְכוּת", "שֶׁתּוֹלָה", "לְשָׁלֹשׁ", "שָׁנִים.", "מֵאַחְאָב.", "וַיֵּשְׁבוּ", "שָׁלֹשׁ", "שָׁנִים", "אֵין", "מִלְחָמָה", "בֵּין", "אֲרָם", "וּבֵין", "יִשְׂרָאֵל.", "אָמַר", "רִבִּי", "יוֹסֵי.", "נֶאֱמַר.", "כָּל", "אוֹתָן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "הָיָה", "עָסוּק", "בְּמִצְוֹת.", "וְכָל", "אוֹתָן", "שְׁתֵּי", "שָׁנִים", "הָיָה", "עָסוּק", "בַּתּוֹרָה.", "וַיי", "דָא", "אָמְרָה", "דָא.", "וַיֵּשְׁבוּ", "שָׁלֹשׁ", "שָׁנִים", "אֵין", "מִלְחָמָה", "בֵּין", "אֲרָם", "וּבֵין", "יִשְׂרָאֵל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 50).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem gradient (x y z : Nat) (a : delay «nebuchadnezzar» x) (b : delay «amnon» y) (c : delay «ahab» z) : (participant «rabbi-yose-b-zevida» = true) ∧
    (x<y ∧ y<z ∧ x+z=2*y) := by
  refine ⟨by decide, ?_⟩
  have : «nebuchadnezzar» ≠ «amnon» := by decide
  have : «nebuchadnezzar» ≠ «ahab» := by decide
  have : «amnon» ≠ «nebuchadnezzar» := by decide
  have : «amnon» ≠ «ahab» := by decide
  have : «ahab» ≠ «nebuchadnezzar» := by decide
  have : «ahab» ≠ «amnon» := by decide
  unfold delay at *
  grind

theorem classify (q : Person) (y : Nat) (a : delay q y) : (participant «rabbi-yose-b-zevida» = true) ∧
    ((y<2 ↔ q=«nebuchadnezzar») ∧ (y>2 ↔ q=«ahab»)) := by
  refine ⟨by decide, ?_⟩
  have : «nebuchadnezzar» ≠ «amnon» := by decide
  have : «nebuchadnezzar» ≠ «ahab» := by decide
  have : «amnon» ≠ «nebuchadnezzar» := by decide
  have : «amnon» ≠ «ahab» := by decide
  have : «ahab» ≠ «nebuchadnezzar» := by decide
  have : «ahab» ≠ «amnon» := by decide
  unfold delay at *
  grind

end Talmud.MeritPostponement
