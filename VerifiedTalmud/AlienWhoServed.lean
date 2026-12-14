import VerifiedTalmud.Catalog
/-! 9:7:1. The flags record whether the ruling follows Rabbi Akiva and whether a non-priest served. Rabbi Akiva gives a court execution by strangling; the Sages leave him to Heaven. The flags record whether the man is a priest and whether he served while impure. Such a priest is not brought to court; the young priests take him out of the courtyard. -/
namespace Talmud.AlienWhoServed
open Catalog

def words : List String := ["משנה:", "הַגּוֹנֵב", "אֶת", "הַקַּסְוָוה", "וְהַמְקַלֵּל", "בַּקֶּסֶם", "וְהַבּוֹעֵל", "אֲרַמִּית", "פּוֹגְעִין", "בָּהֶן.", "כֹּהֵן", "שֶׁשִּׁימֵּשׁ", "בְּטוּמְאָה", "אֵין", "אֶחָיו", "הַכֹּהֲנִים", "מְבִיאִין", "אוֹתוֹ", "לְבֵית", "דִּין", "אֶלָּא", "פִירְחֵי", "כְהוּנָּה", "מוֹצִיאִין", "אוֹתוֹ", "חוּץ", "לָעֲזָרָה", "וּמְפַצְּעִין", "אֶת", "מוֹחוֹ", "בְּגִיזִירִין.", "זָר", "שֶׁשִּׁמֵּשׁ", "בַּקּוֹדֶשׁ", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "בְּחֶנֶק", "וַחֲכָמִים", "אוֹמְרִים", "בִּידֵי", "שָׁמַיִם:"]

abbrev courtExecutes (akivaView alienServed : Bool) := akivaView && alienServed
abbrev byYoungPriests (priest servedImpure : Bool) := priest && servedImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 34).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 11 = ["זָר", "שֶׁשִּׁמֵּשׁ", "בַּקּוֹדֶשׁ", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "בְּחֶנֶק", "וַחֲכָמִים", "אוֹמְרִים", "בִּידֵי", "שָׁמַיִם:"]) ∧
    (courtExecutes false s = false ∧ courtExecutes true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 7 = ["אֵין", "אֶחָיו", "הַכֹּהֲנִים", "מְבִיאִין", "אוֹתוֹ", "לְבֵית", "דִּין"]) ∧
    (byYoungPriests p i = true ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.AlienWhoServed
