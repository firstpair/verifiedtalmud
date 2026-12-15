import VerifiedTalmud.Catalog
/-! 1:4:1–2. The number is the day of Marḥeshvan, the flag that rain fell. From the seventeenth without rain, individuals fast. The first flag says he was appointed over the public, the second that he proved trustworthy. Those appointed overseers who are found faithful pray and are answered. -/
namespace Talmud.IndividualsFastAfterMarheshvan
open Catalog

def paragraph1 : List String := ["משנה:", "הִגִּיעַ", "שִׁבְעָה", "עָשָׂר", "בְּמַרְחֶשְׁוָן", "וְלֹא", "יָרְדוּ", "גְשָׁמִים", "הִתְחִילוּ", "הַיְחִידִים", "מִתְעַנִּין.", "אוֹכְלִין", "וְשׁוֹתִין", "מִשֶּׁחָשֵׁיכָה", "וּמוּתָּרִין", "בִּמְלָאכָה", "וּבִרְחִיצָה", "וּבְסִיכָה", "וּבִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְׁמִישׁ", "הַמִּיטָּה:"]
def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "הֵם", "הַיְּחִידִים.", "אֵילּוּ", "שֶׁהֵן", "מִתְמַנִּין", "פַּרְנָסִין", "עַל", "הַצִּיבּוּר.", "מִכֵּיוָן", "שֶׁהוּא", "מִתְמַנֶּה", "פַּרְנָס", "עַל", "הַצִּיבּוּר", "הוּא", "מִתְפַּלֵּל", "וְנַעֲנֶה.", "אֶלָּא", "מִכֵּיוָן", "שֶׁהוּא", "מִתְמַנֶּה", "פַּרְנָס", "עַל", "הַצִּיבּוּר", "וְנִמְצָא", "נֶאֱמָן", "כְּדַיי", "הוּא", "מַצְלַיָיא", "וּמִתְעַנְיָיא."]

def words : List String := paragraph1 ++ paragraph2
abbrev individualsFast (day : Nat) (rained : Bool) : Bool := decide (17 ≤ day) && !rained
abbrev answered (appointed trustworthy : Bool) : Bool := appointed && trustworthy

theorem textualCase  :
    ((words.drop 1).take 4 = ["הִגִּיעַ", "שִׁבְעָה", "עָשָׂר", "בְּמַרְחֶשְׁוָן"]) ∧
    (individualsFast 17 false = true ∧ individualsFast 16 false = false ∧ individualsFast 17 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 32).take 6 = ["מִכֵּיוָן", "שֶׁהוּא", "מִתְמַנֶּה", "פַּרְנָס", "עַל", "הַצִּיבּוּר"]) ∧
    (answered true t = t ∧ answered false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IndividualsFastAfterMarheshvan
