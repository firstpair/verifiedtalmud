import VerifiedTalmud.Catalog
/-! 4:1:19. The flag marks prayer at the setting sun. Rebbi Yose ben Ḥanina prayed then and wished his lot to be with those who do. The catalog entry rabbi-yose-b-chanina (Hebrew בר חנינא) is taken to be the same Amora. The flags mark a pious person and prayer at the time the day is pushed out. The verse applies to the pious who pray at the end of the day, both conditions together. -/
namespace Talmud.PrayingAtTheSettingSun
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "הָיָה", "מִתְפַּלֵּל", "עִם", "דִּמְדוּמֵי", "חַמָּה", "כְּדֵי", "שֶׁיְהֵא", "עָלָיו", "מוֹרָא", "שָׁמַיִם", "כָּל", "הַיּוֹם.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "וִיְהֵא", "חֶלְקִי", "עִם", "הַמִתְפַּלְלִים", "עִם", "דִּמְדוּמֵי", "חַמָּה", "מַה", "טַעַם", "עַל", "זֹאת", "יִתְפַּלֵּל", "כָּל", "חָסִיד", "אֵלֶיךָ", "לְעֵת", "מְצוֹא.", "מַהוּ", "לְעֵת", "מְצוֹא", "לְעֵת", "מִיצּוּיוֹ", "שֶׁל", "יוֹם."]

abbrev wishedLot (p : Person) (atSunset : Bool) : Bool := decide (p = «rabbi-yose-b-chanina») && atSunset
abbrev fitsVerse (pious atDayEnd : Bool) : Bool := pious && atDayEnd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 5 = ["הָיָה", "מִתְפַּלֵּל", "עִם", "דִּמְדוּמֵי", "חַמָּה"]) ∧
    (wishedLot «rabbi-yose-b-chanina» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 41).take 3 = ["לְעֵת", "מִיצּוּיוֹ", "שֶׁל"]) ∧
    (fitsVerse p e = true ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.PrayingAtTheSettingSun
