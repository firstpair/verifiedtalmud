import VerifiedTalmud.Catalog
/-! 2:2:1–2. The first flag marks writing by day and signing at night, the second Rebbi Simeon’s view. Rebbi Simeon of the Mishnah is taken as Rabbi Shimon bar Yoḥai. The first flag marks a later signature, the second a forgery visible in the document itself. Answering Reish Lakish, Rebbi Joḥanan says the date problem is intrinsic only in the case before them. -/
namespace Talmud.WrittenByDaySignedAtNight
open Catalog

def paragraph1 : List String := ["משנה:", "נִכְתַּב", "בַּיּוֹם", "וְנֶחְתַּם", "בַּיּוֹם", "בַּלַּיְלָה", "וְנֶחְתַּם", "בַּלַּיְלָה", "בַּלַּיְלָה", "וְנֶחְתַּם", "בַּיּוֹם", "כָּשֵׁר.", "בַּיּוֹם", "וְנֶחְתַּם", "בַּלַּיְלָה", "פָסוּל", "רִבִּי", "שִׁמְעוֹן", "מַכְשִׁיר", "שֶׁהָיָה", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כָּל", "הַגִּיטִּין", "שֶׁנִּכְתְּבְוּ", "בַיּוֹם", "וְנֶחְתְּמוּ", "בַלַּיְלָה", "פְּסוּלִין", "חוּץ", "מִגִּיטֵּי", "נָשִׁים."]
def paragraph2 : List String := ["הלכה:", "נִכְתַּב", "בַּיּוֹם", "וְנֶחְתַּם", "בַּיּוֹם", "כוּל׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "פָּסוּל", "מִפְּנֵי", "אֲכִילַת", "פֵּירוֹת.", "אָמַר", "לֵיהּ", "רֵישׁ", "לָקִישׁ.", "מֵעַתָּה", "תָחוּשׁ", "לַגִיטִּין", "הַבָּאִין", "מִמְּדִינַת", "הַיָּם", "שֶׁמָּא", "נִכְתְּבוּ", "בַיּוֹם", "וְנֶחְתְּמוֹ", "בַלַּיְלָה.", "אָמַר", "לֵיהּ.", "זֶה", "זִיּוּפוֹ", "מִתּוֹכוֹ", "וְזֶה", "זִיּוּפוֹ", "מִדָּבָר", "אַחֵר."]

def words : List String := paragraph1 ++ paragraph2
abbrev validDocument (dayThenNight shimonView : Bool) := !dayThenNight || shimonView
abbrev invalidated (signedLater forgeryInDocument : Bool) := signedLater && forgeryInDocument

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 4 = ["פָסוּל", "רִבִּי", "שִׁמְעוֹן", "מַכְשִׁיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 46).take 4 = ["אָמַר", "לֵיהּ", "רֵישׁ", "לָקִישׁ."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 7 = ["בַּיּוֹם", "וְנֶחְתַּם", "בַּלַּיְלָה", "פָסוּל", "רִבִּי", "שִׁמְעוֹן", "מַכְשִׁיר"]) ∧
    (validDocument true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 7 = ["זֶה", "זִיּוּפוֹ", "מִתּוֹכוֹ", "וְזֶה", "זִיּוּפוֹ", "מִדָּבָר", "אַחֵר."]) ∧
    (invalidated true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WrittenByDaySignedAtNight
