import VerifiedTalmud.Catalog
/-! 2:3:2. A true flag marks a well as large as the two-seah measure. Only room for the head and most of the cow is needed. Areas are in a common unit with the limit set at 2. The inference is drawn for Rabbi Yuda’s view from Rabbi Shimon ben Elazar. -/
namespace Talmud.WellInTwoSeahMeasure
open Catalog

def words : List String := ["הלכה:", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "בְּאֵר", "מָהוּ", "שֶׁתַּעֲלֶה", "מִמִּידַּת", "סְאָתַיִם.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "בְּאֵר", "שֶׁיֵּשׁ", "בָּהּ", "מִידַּת", "סְאָתַיִם", "אֵינוֹ", "צָרִיךְ", "לְהַרְחִיק", "מִמֶּנָּה", "אֶלָּא", "מְלֹא", "רֹאשָׁהּ", "וְרוּבָּהּ", "שֶׁלְפָּרָה.", "הָדָא", "אָמְרָה", "שֶׁהַבְּאֵר", "עוֹלָה", "מִמִּידַּת", "סְאָתַיִם."]

abbrev mustDistance (wellFillsMeasure : Bool) := !wellFillsMeasure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 14).take 3 = ["שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 13 = ["בְּאֵר", "שֶׁיֵּשׁ", "בָּהּ", "מִידַּת", "סְאָתַיִם", "אֵינוֹ", "צָרִיךְ", "לְהַרְחִיק", "מִמֶּנָּה", "אֶלָּא", "מְלֹא", "רֹאשָׁהּ", "וְרוּבָּהּ"]) ∧
    (mustDistance w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (well : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 32).take 5 = ["הָדָא", "אָמְרָה", "שֶׁהַבְּאֵר", "עוֹלָה", "מִמִּידַּת"]) ∧
    (well ≤ 2 → (2 - well) + well = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WellInTwoSeahMeasure
