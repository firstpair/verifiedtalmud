import VerifiedTalmud.Catalog
/-! 1:2:14. Rabbi Zeira’s strict exclusion applies now and ceases after one growth unit exactly when the mature amount lies in a three-unit interval. For two commensurable amounts, the strict shortfall mentioned for olives and grapes persists under addition. This arithmetic does not assign a new ruling to mixed liquids. -/
namespace Talmud.ZeiraThirdGrowth
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "זְעִירָא", "כְּתִיב", "עַשֵּׂר", "תְעַשֵּׂר", "אֵת", "כָּל", "תְּבוּאַת", "זַרְעֶךָ.", "דָּבָר", "שֶׁהוּא", "נִזְרָע", "וּמַצְמִיחַ", "יָצָא", "פָּחוֹת", "מִשְּׁלִישׁ", "שֶׁאֵינוֹ", "נִזְרֶָע", "וּמַצְמִיחַ.", "רִבִּי", "חִינְנָא", "בְשֵׁם", "רִבִּי", "זֵיתִים", "וַעֲנָבִים", "שֶׁלֹּא", "הֵבִיאוּ", "שְׁלִישׁ", "אַף", "הַמַּשְׁקִין", "הַיּוֹצְאִין", "מֵהֶן.", "לְהַכְשִׁיר", "אֵין", "מַכְשִׁירִין."]

def immature (size ripe : Nat) := 3 * size < ripe

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["בְשֵׁם", "רִבִּי", "זֵיתִים"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 10 = ["דָּבָר", "שֶׁהוּא", "נִזְרָע", "וּמַצְמִיחַ", "יָצָא", "פָּחוֹת", "מִשְּׁלִישׁ", "שֶׁאֵינוֹ", "נִזְרֶָע", "וּמַצְמִיחַ."]) ∧
    ((immature n m ∧ ¬ immature (n+1) m) ↔ 3*n < m ∧ m ≤ 3*n+3) := by
  refine ⟨by decide, ?_⟩
  unfold immature
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 12 = ["זֵיתִים", "וַעֲנָבִים", "שֶׁלֹּא", "הֵבִיאוּ", "שְׁלִישׁ", "אַף", "הַמַּשְׁקִין", "הַיּוֹצְאִין", "מֵהֶן.", "לְהַכְשִׁיר", "אֵין", "מַכְשִׁירִין."]) ∧
    (immature a c → immature b d → immature (a+b) (c+d)) := by
  refine ⟨by decide, ?_⟩
  unfold immature
  omega

end Talmud.ZeiraThirdGrowth
