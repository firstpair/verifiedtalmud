import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScribesInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:3:12.
MODELING: Compare permissions for scribes to interrupt, as cited to explain the conduct reported by Rabbi Zeira. Restrict the additional category to the named mitzvah domain. -/

def ordinary (shema : Prop) := shema

def broad (shema : Prop) (prayer : Prop) (other : Prop) := shema ∨ prayer ∨ other

def attribution12 : List String := ["אָמַר", "רִבִּי", "זְעִירָא.", "רִבִּי", "אָחָא", "מַפְסִיק", "וְקָאִים", "דּוּ", "חָשַׁשׁ", "כְּהָדֵין", "תַּנָּיָיא.", "דְּתַנֵּי", "כּוֹתְבֵי", "סְפָרִים", "תְּפִילִּין", "וּמְזוּזוֹת", "מַפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "וְאֵין", "מַפְסִיקִין", "לִתְפִילָה.", "רִבִּי", "חֲנַנְיָה", "בֶּן", "עֲקַבְיָה", "אוֹמֵר", "כְּשֵׁם", "שֶׁמַּפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "כָּךְ", "מַפְסִיקִין", "לִתְפִילָה", "וְלִתְפִילִין", "וְלִשְׁאָר", "מִצְוֹתֶיהָ", "שֶׁלְתּוֹרָה."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution12.drop 1).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rav-aha» then decide ((attribution12.drop 3).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-hananyah-b-akabia» then decide ((attribution12.drop 22).take 4 = ["רִבִּי", "חֲנַנְיָה", "בֶּן", "עֲקַבְיָה"]) else
  false

theorem distinctObligations (shema : Prop) (prayer : Prop) (other : Prop) : (participant «rav-zera» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-hananyah-b-akabia» = true) ∧
    (¬(ordinary shema ↔ broad shema prayer other) ↔ ¬shema ∧ (prayer ∨ other)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary broad at *
  grind

theorem prayerContrast (shema : Prop) (prayer : Prop) (other : Prop) : (participant «rav-zera» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-hananyah-b-akabia» = true) ∧
    (¬other → broad shema prayer other → ¬ordinary shema → prayer) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary broad at *
  grind

end Talmud.ScribesInterruption
