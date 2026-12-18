import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:3:4-7. The discussion contrasts an oath against eating with Rabbi’s explicit double wording and distinguishes drinking-only language.
MODEL: Compare the inferred scope for ordinary edible and drinkable items. Leave the disputed derivation from the double wording open.
-/
namespace Talmud.EatingDrinkingFormula
open Catalog

def test (v : Person) (eatingClause drinkingClause ate drank : Prop) := v=«rabi» ∧ (eatingClause ∧ (ate ∨ drank) ∨ drinkingClause ∧ drank)

def attribution4 : List String := ["רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "פִינְחָס", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל.", "וְאָכַל", "אוֹכְלִין", "שֶׁאֵינָן", "רְאוּיִין", "לַאֲכִילָה.", "וְשָׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָיה.", "פָּטוּר.", "מִפְּנֵי", "שֶׁשָּׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָיה.", "אֲבָל", "אִם", "[אָכַל", "אוֹכְלִין", "שֶׁהֵן", "רְאוּיִין", "לַאֲכִילָה.]", "שָׁתָה", "מַשְׁקִין", "שֶׁהֵן", "רְאוּיִין", "לִשְׁתִיָיה", "חַיָיב.", "לֹא", "שְׁבוֹעָה", "שֶׁלֹּא", "אוֹכַל", "אָמַר.", "נִיחָא", "כְמַתְנִיתָן.", "דַּאֲנָן", "אָמְרִין.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל.", "כְּרִבִּי.", "דּוּ", "אָמַר.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְשֶׁלֹּא", "אֶשְׁתֶּה."]
def attribution5 : List String := ["רִבִּי", "חִינְנָה", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "[הָאוֹכֵל", "וְשׁוֹתֶה", "בְּהֶעְלֵם", "אַחַת", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]
def attribution6 : List String := ["רִבִּי", "אַבָּא", "מָרִי", "שָׁמַע", "לָהּ", "מִן", "הָדָא.]", "לֹא", "אָכַלְתִּי", "בְאוֹנִי.", "אֶלָּא", "שָׁתִיתִי."]

def participant (p : Person) : Bool :=
  if p = «hanania-citing-pinchas-on-oaths» then decide ((attribution4.drop 0).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-pinchas» then decide ((attribution4.drop 3).take 2 = ["רִבִּי", "פִינְחָס"]) else
  if p = «hinena-yoma-one-lapse» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "חִינְנָה"]) else
  if p = «rebbi-abba-mari» then decide ((attribution6.drop 0).take 3 = ["רִבִּי", "אַבָּא", "מָרִי"]) else
  false

theorem criterion (a d : Prop) :
    (participant «hanania-citing-pinchas-on-oaths» = true ∧
     participant «rabbi-pinchas» = true ∧
     participant «hinena-yoma-one-lapse» = true ∧
     participant «rebbi-abba-mari» = true) ∧
    (test «rabi» True False a d ∧ ¬test «rabi» False True a d ↔ a ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a d : Prop) :
    (participant «hanania-citing-pinchas-on-oaths» = true ∧
     participant «rabbi-pinchas» = true ∧
     participant «hinena-yoma-one-lapse» = true ∧
     participant «rebbi-abba-mari» = true) ∧
    ((test «rabi» True True a d ↔ test «rabi» True False a d) ∧ (d → test «rabi» False True a d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EatingDrinkingFormula
