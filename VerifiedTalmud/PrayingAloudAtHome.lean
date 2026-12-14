import VerifiedTalmud.Catalog
/-! 4:1:6. A true flag is his house and a false flag the synagogue. No place is specified for Rabbi Abba bar Zavda, so his practice is modeled as the same everywhere. -/
namespace Talmud.PrayingAloudAtHome
open Catalog

def words : List String := ["רִבִּי", "אַבָּא", "בַּר", "זַבְדָּא", "מַצְלֵי", "בְקָלָא.", "רִבִּי", "יוֹנָה", "כַּד", "הֲוָה", "מַצְלֵי", "בִּכְנִישְׁתָּא", "הֲוָה", "מַצְלֵי", "בִלְחִישָׁה.", "כַּד", "הֲוָה", "מַצְלֵי", "בְּבֵיתָא", "הֲוָה", "מַצְלֵי", "בְקָלָא", "עַד", "דְּיַילְפוּן", "בְּנֵי", "בֵייתֵיהּ", "צְלוּתָא", "מִינֵּיהּ.", "אָמַר", "רִבִּי", "מָנָא", "וּבְנֵי", "בֵּיתֵיהּ", "דְּאַבָּא", "יָלְפָא", "צְלוּתָא", "מִינֵּיהּ."]

abbrev yonahAloud (atHome : Bool) := atHome
abbrev abbaAloud (_atHome : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 1).take 3 = ["אַבָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 7).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 30).take 1 = ["מָנָא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 8).take 7 = ["כַּד", "הֲוָה", "מַצְלֵי", "בִּכְנִישְׁתָּא", "הֲוָה", "מַצְלֵי", "בִלְחִישָׁה."] ∧
     (words.drop 15).take 7 = ["כַּד", "הֲוָה", "מַצְלֵי", "בְּבֵיתָא", "הֲוָה", "מַצְלֵי", "בְקָלָא"]) ∧
    (yonahAloud h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "אַבָּא", "בַּר", "זַבְדָּא", "מַצְלֵי", "בְקָלָא."]) ∧
    (abbaAloud h ≠ yonahAloud h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PrayingAloudAtHome
