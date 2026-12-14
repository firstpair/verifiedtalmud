import VerifiedTalmud.Catalog
/-! 2:1:13. The flags mark a circumcision and that it is done by day. All circumcisions must be by day, from “and on the day”. The reciter, Rebbi Yose, is not linked: the passage does not settle which Rebbi Yose he is. The flags mark a menstruant or a woman after childbirth and that her time has passed. Everyone else immerses by day; they immerse by day only once their time has passed, as Rebbi Ḥiyya bar Abba expounded in Tyre. -/
namespace Talmud.CircumcisionByDayImmersionAtNight
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "יוֹסֵי", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "מְנַיִין", "לְכָל", "הַנִּימוֹלִים", "שֶׁלֹּא", "יְהוּ", "נִימּוֹלִים", "אֶלָּא", "בָיּוֹם.", "תַּלְמוּד", "לוֹמַר", "וּבַיּוֹם.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "וְיֵשׁ", "כָּאן", "זוֹ.", "כָּל", "מְחוּיָיבֵי", "טְבִילוֹת", "טוֹבְלִין", "כְּדַרְכָּן", "בַּיּוֹם", "חוּץ", "מִנִּידָּה", "וְיוֹלֶדֶת", "שֶׁאֵינָהּ", "טוֹבֶלֶת", "אֶלָּא", "בַלַּיְלָה.", "נִידָּה", "שֶׁעָבַר", "זְמַנָּהּ", "טוֹבֶלֶת", "בֵּין", "בַּיּוֹם", "בֵּין", "בַּלַּיְלָה.", "דְּרָשָׁהּ", "רִבִּי", "חִיָיה", "בַּר", "אַבָּא", "לְצוֹרָאֵי.", "נִידָּה", "שֶׁעָבַר", "זְמַנָּהּ", "טוֹבֶלֶת", "בֵּין", "בַּיּוֹם", "בֵּין", "בַּלַּיְלָה.", "תַּמָּן", "אָמְרִין.", "אֲפִילוּ", "עָבַר", "זְמַנָּהּ.", "מִפְּנֵי", "חָמוֹתָהּ", "וּמִפְּנֵי", "כַלָּתָהּ.", "אִשָׁה", "אַחַת", "מִשֶׁלְּרַבּוֹתֵינוּ", "רָאוּ", "אוֹתָהּ", "טוֹבֶלֶת", "כְּדַרְכָּהּ", "בַּיּוֹם.", "נֹאמַר.", "מְעוֹבֶרֶת", "זְמַן", "הָיְיתָה."]

abbrev circValid (circumcision byDay : Bool) : Bool := !circumcision || byDay
abbrev mayImmerseByDay (niddahOrBirth pastTime : Bool) : Bool := !niddahOrBirth || pastTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 46).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 6).take 7 = ["מְנַיִין", "לְכָל", "הַנִּימוֹלִים", "שֶׁלֹּא", "יְהוּ", "נִימּוֹלִים", "אֶלָּא"]) ∧
    (circValid true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 30).take 6 = ["חוּץ", "מִנִּידָּה", "וְיוֹלֶדֶת", "שֶׁאֵינָהּ", "טוֹבֶלֶת", "אֶלָּא"]) ∧
    (mayImmerseByDay false p = true ∧ (mayImmerseByDay true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CircumcisionByDayImmersionAtNight
