import VerifiedTalmud.Catalog
/-! 5:4:1. A donkey may not go out with its saddle cloth unless it is tied on. The flags mark a donkey and a tied cloth. Rabbi Elazar ben Azarya’s cow went out with a strap between its horns, against the Sages’ wish. The flag marks the strap. -/
namespace Talmud.RabbiElazarBenAzaryasCow
open Catalog

def words : List String := ["משנה:", "אֵין", "חֲמוֹר", "יוֹצֵא", "בַּמַּרְדַּעַת", "בִּזְמַן", "שֶׁאֵינָהּ", "קְשׁוּרָה", "לוֹ", "וְלֹא", "בַזוּג", "אַף", "עַל", "פִּי", "שֶׁהוּא", "פָקוּק", "וְלֹא", "בְסוּלָּם", "שֶׁבְּצַוָּארוֹ", "וְלֹא", "בִרְצוּעָה", "שֶׁבְּרַגְלוֹ.", "אֵין", "הַתַּרְנְגוֹלִין", "יוֹצְאִין", "בְּחוּטִין", "וְלֹא", "בִרְצוּעוֹת", "שֶׁבְּרַגְלֵיהֶן.", "וְאֵין", "הַזְּכָרִים", "יוֹצְאִין", "בַּעֲגָלָה", "שֶׁתַּחַת", "הָאַלְיָה", "שֶׁלָּהֶן", "וְאֵין", "הָרְחֵלִים", "יוֹצְאוֹת", "חֲנוּנוֹת", "וְאֵין", "הָעֵגֶל", "יוֹצֵא", "בַגִּימוּן", "וְלֹא", "פָרָה", "בְּעוֹר", "הַקּוּפָּד", "וְלֹא", "בִרְצוּעָה", "שֶׁבֵּין", "קַרְנֶיהָ.", "פָּרָתוֹ", "שֶׁל", "רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "הָיְתָה", "יוֹצְאָה", "בִרְצוּעָה", "שֶׁבֵּין", "קַרְנֶיהָ", "שֶׁלֹּא", "בִרְצוֹן", "חֲכָמִים:"]

abbrev mayGoOut (donkey boundSaddle : Bool) : Bool := !donkey || boundSaddle
abbrev cowWent (p : Person) (strap : Bool) : Bool := decide (p = «rabbi-elazar-b-azaryah») && strap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 54).take 4 = ["רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 8 = ["אֵין", "חֲמוֹר", "יוֹצֵא", "בַּמַּרְדַּעַת", "בִּזְמַן", "שֶׁאֵינָהּ", "קְשׁוּרָה", "לוֹ"]) ∧
    (mayGoOut true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 52).take 8 = ["פָּרָתוֹ", "שֶׁל", "רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "הָיְתָה", "יוֹצְאָה"]) ∧
    (cowWent «rabbi-elazar-b-azaryah» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiElazarBenAzaryasCow
