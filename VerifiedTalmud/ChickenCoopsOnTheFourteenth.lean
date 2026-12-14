import VerifiedTalmud.Catalog
/-! 4:8:1–2. The mishna permits it on the fourteenth of Nisan, which implies it is forbidden on the festival days; the flag marks a female donkey in heat, and in general breeding animals on the festival days is forbidden. A female donkey that seeks a male may be bred on the festival days so she does not cool off. -/
namespace Talmud.ChickenCoopsOnTheFourteenth
open Catalog

def paragraph1 : List String := ["משנה:", "מוֹשִׁיבִין", "שׁוֹבָכִין", "לַתַּרְנְגוֹלִין", "בְּאַרְבָּעָה", "עָשָׂר.", "וְתַרְנְגוֹלֶת", "שֶׁבָּרְחָה", "מַחֲזִירִין", "אוֹתָהּ", "לִמְקוֹמָהּ.", "וְאִם", "מֵתָה", "מוֹשִׁיבִין", "אַחֶרֶת", "תַּחְתֶּיהָ.", "גּוֹרְפִין", "מִתַּחַת", "רַגְלֵי", "בְהֵמָה", "בְאַרְבָּעָה", "עָשָׂר", "וּבַמּוֹעֵד", "מְסַלְּקִין", "לַצְּדָדִין.", "מוֹלִיכִין", "וּמְבִיאִין", "כֵּלִים", "מִבֵּית", "הָאוּמָּן", "אַף", "עַל", "פִּי", "שֶׁאֵינָם", "לְצוֹרֶךְ", "הַמּוֹעֵד:"]
def paragraph2 : List String := ["הלכה:", "מוֹשִׁיבִין", "שׁוֹבָכִין", "לְתַרְנוֹגַלִּין", "בְּאַרְבָּעָה", "עָשָׂר.", "הָא", "בְמוֹעֵד", "אָסוּר.", "אֵין", "מַרְבִּיעִין", "אֶת", "הַבְּהֵמָה", "בְמוֹעֵד.", "אֲבָל", "מוֹלִיכִין", "אוֹתָהּ", "לַבָּקוֹרֶת.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "חֲמוֹרָה", "שֶׁהִיא", "תוֹבַעַת", "זָכָר", "מַרְבִּיעִין", "אוֹתָהּ", "שֶׁלֹּא", "תֵיצַן.", "וּשְׁאָר", "כָּל", "הַבְּהֵמָה", "מוֹלִיכִין", "אוֹתָהּ", "לַבָּקוֹרֶת.", "וּמְקִיזִין", "דָּם", "לָאָדָם", "וְלַבְּהֵמָה", "בְמוֹעֵד.", "וְאֵין", "מוֹנְעִין", "רְפוּאָה", "מֵאָדָם", "וּמִבְּהֵמָה", "בְמוֹעֵד."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayBreed (onFestival femaleDonkeyInHeat : Bool) : Bool := !onFestival || femaleDonkeyInHeat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 53).take 3 = ["לַבָּקוֹרֶת.", "רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 4 = ["מוֹשִׁיבִין", "שׁוֹבָכִין", "לַתַּרְנְגוֹלִין", "בְּאַרְבָּעָה"]) ∧
    (mayBreed false d = true ∧ mayBreed true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 6 = ["חֲמוֹרָה", "שֶׁהִיא", "תוֹבַעַת", "זָכָר", "מַרְבִּיעִין", "אוֹתָהּ"]) ∧
    (mayBreed true true = true ∧ mayBreed f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChickenCoopsOnTheFourteenth
