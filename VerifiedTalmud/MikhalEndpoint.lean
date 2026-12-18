import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 5:4:4. The objection juxtaposes Mikhal’s childlessness until death with Ithream’s birth to Eglah.
MODEL: Conditional on linking the names in the homily and assuming a birth by the day of death. Distinguish inclusive from exclusive endpoints.
-/
namespace Talmud.MikhalEndpoint
open Catalog

def birth (mother child : Person) (day last : Nat) :=
  mother = «eglah» ∧ child = «ithream» ∧ day ≤ last

def untilDay (mother : Person) (inclusive : Bool) (day last : Nat) :=
  mother = «mikhal» ∧ (if inclusive then last < day else last ≤ day)

def attribution4 : List String := ["כְּתִיב", "וַיָּשָׁב", "דָּוִד", "לְבָרֵךְ", "אֶת", "בֵּיתוֹ", "וַתֵּצֵא", "מִיכַל", "בַּת", "שָׁאוּל", "לִקְרָאתוֹ", "וגו׳.", "מָהוּ", "אֶחָד", "הָרֵיקִים.", "אָמַר", "אַבָּא", "בַּר", "כַּהֲנָא.", "הָרֵיקִים", "שֶׁבָּרֵיקִים.", "זֶה", "אָרְכֵיסְטֵיס.", "אָמְרָה.", "הַיּוֹם", "נִגְלָה", "כְבוֹד", "בֵּית", "אַבָּא.", "אָמְרוּ", "עָלָיו", "עַל", "בֵּית", "שָׁאוּל", "שֶׁלֹּא", "נִרְאֶה", "מֵהֶם", "לֹא", "עֵקֶב", "וְלֹא", "גוֹדֶל", "מִימֵיהֶם.", "הָדָא", "הוּא", "דִכְתִיב", "וַיָּבֹא", "אֶל", "גִּדְרוֹת", "הַצֹּאן", "אֲשֶׁר", "עַל", "הַדֶּרֶךְ", "וְשָׁם", "מְעָרָה.", "רִבִּי", "אָבוּן", "בְּשֵׁם", "רִבִּי", "לָעְזָר.", "גָּדֵר", "לִפְנִים", "מִגָּדֵר", "הָיָה.", "וַיָּבֹא", "שָׁאוּל", "לְהָסֵךְ", "אֶת", "רַגְלָיו.", "וַהֲוָה", "חֲמִי", "לֵיהּ", "מְשׁוּלְשָׁל", "צִיבְחַד", "וּמְסַלֵּיק", "צִיבְחַד.", "מְשׁוּלְשָׁל", "צִיבְחַד", "וּמְסַלֵּיק", "צִיבְחַד.", "אֲמַר", "[דָּוִד].", "הֵיאַךְ", "מִינְגַּע", "בְּהָדֵין", "גּוּפָא", "צַדִּיקָא.", "הָדָא", "הִיא", "דוּ", "אָמַר", "לֵיהּ.", "הִנֵּה", "הַיּוֹם", "הַזֶּה", "רָאוּ", "עֵינֶיךָ", "אֵת", "אֲשֶׁר", "נְתָנְךָ", "הַיּוֹם", "בְּיָדִי", "בַּמְּעָרָה", "וְאָמַר", "לַהֲרָגְךָ.", "וָאָחוּס", "עָלֶיךָ", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "וַתָּחָס", "עָלֶיךָ.", "צְנִיעוּתָךְ", "חָסָת", "עָלֶיךָ.", "וַיֹּאמֶר", "דָּוִד", "אֶל", "מִיכַל", "לִפְנֵי", "יְי", "אֲשֶׁר", "בָּחַר", "בִּי", "מֵאָבִיךְ", "וגו׳.", "וּנְקַלּוֹתִי", "עוֹד", "מִזּאת", "וְהָיִיתִי", "שָׁפָל", "בְּעֵינָיי", "וְעִם", "הָאֲמָהוֹת", "אֲשֶׁר", "אָמַרְתְּ", "עִמָּם", "אִכָּבֵדָה.", "שֶׁאֵינָן", "אֲמָהוֹת", "אֶלָּא", "אִימָּהוֹת.", "וּמַה", "נֶעֶנְשָׁה.", "וּלְמִיכַל", "בַּת", "שָׁאוּל", "לֹא", "הָיָה", "לָהּ", "וָולֶד", "עַד", "יוֹם", "מוֹתָהּ.", "וְהָכְתִיב", "הַשִּׁישִּׁי", "יִתְרְעָם", "לְעֶגְלָה", "אִשְׁתּוֹ.", "שֶׁגָּעַת", "כְּעֶגְלָה", "וָמֵתָה."]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution4.drop 1).take 2 = ["וַיָּשָׁב", "דָּוִד"]) else
  if p = «king-saul» then decide ((attribution4.drop 7).take 4 = ["מִיכַל", "בַּת", "שָׁאוּל", "לִקְרָאתוֹ"]) else
  if p = «rebbi-abba-b-kahana» then decide ((attribution4.drop 16).take 3 = ["אַבָּא", "בַּר", "כַּהֲנָא."]) else
  if p = «rabbi-abun-jerusalem» then decide ((attribution4.drop 54).take 2 = ["רִבִּי", "אָבוּן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 56).take 3 = ["בְּשֵׁם", "רִבִּי", "לָעְזָר."]) else
  false

theorem unique (d n : Nat) :
    (participant «king-david» = true ∧
     participant «king-saul» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((birth «eglah» «ithream» d n ∧ untilDay «mikhal» false d n) ↔ d=n) := by
  refine ⟨by decide, ?_⟩
  simp [birth,untilDay]; omega

theorem impossible (n : Nat) :
    (participant «king-david» = true ∧
     participant «king-saul» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (¬ ∃ d, birth «eglah» «ithream» d n ∧ untilDay «mikhal» true d n) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨d,h,p⟩
  simp [birth,untilDay] at *
  omega

theorem forcesReading (n : Nat) (i : Bool) :
    (participant «king-david» = true ∧
     participant «king-saul» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((∃ d, birth «eglah» «ithream» d n ∧ untilDay «mikhal» i d n) ↔ i=false) := by
  refine ⟨by decide, ?_⟩
  cases i
  · exact ⟨fun _ => rfl,fun _ => ⟨n,(unique n n).2.mpr rfl⟩⟩
  · exact iff_of_false (impossible n).2 (by decide)

end Talmud.MikhalEndpoint
