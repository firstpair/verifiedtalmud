import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9:4:5–6. The flag records that the marriage is a fit one. Rabbi Yosa reports the correction from Rabbi Hila. The flag separates the wife from her slaves. -/
namespace Talmud.FitWifeAndHerSlaves
open Catalog

def paragraph5 : List String := ["אָמַר", "רִבִּי", "יוֹסֵה.", "כָּל", "שָׁעָה", "הַוְיָא", "רִבִּי", "הִילָא", "אָמַר", "לִי.", "תְּנֵי", "מַתְנִיתָךְ.", "יוֹרְשָׁהּ", "וּמִיטַמֵּא", "לָהּ.", "וְתַנִּי", "כֵן.", "מְטַמֵּא", "הוּא", "אָדָם", "בְּאִשְׁתּוֹ", "הַכְּשֵׁירָה.", "וְאִינוֹ", "מִיטַמֵּא", "בְּאִשְׁתּוֹ", "פְסוּלָה."]
def paragraph6 : List String := ["רִבִּי", "אָבוּן", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "עַבְדֵי", "שְׁנִיּוֹת", "מַהוּ", "שֶׁיֹּאכְלוּ", "בַתְּרוּמָה.", "אָמַר", "לֵיהּ.", "שְׁתוֹק", "וְיָפֶה", "לָךְ.", "הִיא", "אוֹכֶלֶת", "וַעֲבָדֶיהָ", "אֵינָן", "אוֹכְלִין."]

def words : List String := paragraph5 ++ paragraph6
abbrev defiles (fit : Bool) := fit
abbrev eats (isWife : Bool) := isWife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 7).take 1 = ["הִילָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((paragraph5.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  if p = «rabbi-abun-jerusalem» then decide ((paragraph6.drop 0).take 2 = ["רִבִּי", "אָבוּן"]) else
  if p = «mana-secondary-marriage» then decide ((paragraph6.drop 4).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «mana-secondary-marriage» = true) ∧
    ((inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 17).take 5 = ["מְטַמֵּא", "הוּא", "אָדָם", "בְּאִשְׁתּוֹ", "הַכְּשֵׁירָה."]) ∧
    (defiles f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «mana-secondary-marriage» = true) ∧
    ((inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 42).take 5 = ["הִיא", "אוֹכֶלֶת", "וַעֲבָדֶיהָ", "אֵינָן", "אוֹכְלִין."]) ∧
    (eats w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FitWifeAndHerSlaves
