import VerifiedTalmud.Catalog
/-! 1:2:1. The first flag marks Rebbi Eleazar ben Azariah’s view, the second the intermediate days of a holiday rather than the Sabbatical year. He forbids new canals at both times. The flags are as before. The Sages permit a new canal in the Sabbatical year; on the holiday only broken ones are repaired. -/
namespace Talmud.NewCanalsOnTheHoliday
open Catalog

def words : List String := ["משנה:", "רִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "אוֹמֵר", "אֵין", "עוֹשִׂין", "אֶת", "הָאַמָּה", "בַּתְּחִילָּה", "בַּמּוֹעֵד", "וּבַשְּׁבִיעִית", "וַחֲכָמִים", "אוֹמְרִים", "עוֹשִׂין", "אֶת", "הָאַמָּה", "בַּתְּחִלָּה", "בַּשְּׁבִיעִית", "וּמְתַקְּנִין", "אֶת", "הַמְּקוּלְקֶלֶת", "בַּמּוֹעֵד.", "וּמְתַקְּנִין", "אֶת", "קִילְקוּלֵי", "הַמַּיִם", "שֶׁבִּרְשׁוּת", "הָרַבִּים", "וְחוֹטְטִין", "אוֹתָן.", "וּמְתַקְּנִין", "אֶת", "הַדְּרָכִים", "וְאֶת", "הָרְחוֹבוֹת", "וְאֶת", "מִקְווֹת", "הַמַּיִם", "וְעוֹשִׂין", "כָּל", "צוֹרְכֵי", "הָרַבִּים", "וּמְצַיְינִין", "אֶת", "הַקְּבָרוֹת", "וְיוֹצְאִין", "אַף", "עַל", "הַכִּלְאַיִם:"]

abbrev mayDigNewCanal (eleazarView holiday : Bool) : Bool := !eleazarView && !holiday

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 1).take 4 = ["רִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 6).take 7 = ["אֵין", "עוֹשִׂין", "אֶת", "הָאַמָּה", "בַּתְּחִילָּה", "בַּמּוֹעֵד", "וּבַשְּׁבִיעִית"]) ∧
    (mayDigNewCanal true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 15).take 5 = ["עוֹשִׂין", "אֶת", "הָאַמָּה", "בַּתְּחִלָּה", "בַּשְּׁבִיעִית"]) ∧
    (mayDigNewCanal false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NewCanalsOnTheHoliday
