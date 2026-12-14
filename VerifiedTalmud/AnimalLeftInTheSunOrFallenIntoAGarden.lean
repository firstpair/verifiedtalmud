import VerifiedTalmud.Catalog
/-! 6:2:1. The flags record that he left it in the sun, that he handed it to a deaf person, an imbecile or a minor, and that he handed it to a shepherd, who takes his place. If it fell, he pays the benefit; if it went down normally, the damage. The amounts are illustrative. Rabbi Shimon’s further ruling is not modeled. -/
namespace Talmud.AnimalLeftInTheSunOrFallenIntoAGarden
open Catalog

def words : List String := ["משנה:", "הִנִּיחָהּ", "בַּחַמָּה", "אוֹ", "שֶׁמְּסָרָהּ", "בְּיָד", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "וְיָצְתָה", "וְהִזִּיקָה", "חַיָיב.", "מְסָרָהּ", "לָרוֹעֶה", "נִכְנָס", "הָרוֹעֶה", "תַחְתָּיו.", "נָפְלָה", "לַגִּינָּה", "וְהִזִּיקָה", "מְשַׁלֶּמֶת", "מַה", "שֶׁנֶּהֱנֵית.", "יָרְדָה", "כְדַרְכָּהּ", "וְהִזִּיקָה", "מְשַׁלֶּמֶת", "מַה", "שֶׁהִזִּיקָה.", "כֵּיצַד", "מְשַׁלֶּמֶת", "מַה", "שֶׁהִזִּיקָה.", "שָׁמִין", "בֵּית", "סְאָה", "בְּאוֹתָהּ", "שָׂדֶה", "כַּמָּה", "הָיְתָה", "יָפָה", "וְכַמָּה", "הִיא", "יָפָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אָכְלָה", "פֵירוֹת", "גְּמוּרִין", "מְשַׁלֶּמֶת", "פֵּירוֹת", "גְּמוּרִין", "אִם", "סְאָה", "סְאָה", "אִם", "סָאתַיִם", "סָאתַיִם."]

abbrev ownerLiable (sun incompetentKeeper shepherd : Bool) := (sun || incompetentKeeper) && !shepherd
abbrev payment (fell : Bool) (benefit damage : Nat) : Nat := if fell then benefit else damage

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 44).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 4 = ["מְסָרָהּ", "לָרוֹעֶה", "נִכְנָס", "הָרוֹעֶה"]) ∧
    (ownerLiable s true false = true ∧ ownerLiable s i true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["נָפְלָה", "לַגִּינָּה", "וְהִזִּיקָה", "מְשַׁלֶּמֶת", "מַה"]) ∧
    (payment true 3 10 = 3 ∧ payment false 3 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalLeftInTheSunOrFallenIntoAGarden
