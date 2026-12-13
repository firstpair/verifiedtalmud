import VerifiedTalmud.Catalog
/-! 3:11:4. Three reports of permission to pass in front of an image. A named precedent appears only in the last. -/
namespace Talmud.ThreePassageReports
open Catalog

def words : List String := ["גַּמְלִיאֵל", "זוּגָא", "הֲוָה", "מִיסְתַּמֵּיךְ", "בְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מַטּוֹן", "בָּהוּ", "תַבְנִיתָא.", "אָמַר", "לֵיהּ.", "מָהוּ", "נִיעֲבוֹר", "קוּמוּי.", "אָמַר", "לֵיהּ.", "עֲבוֹר", "קוֹמוֹי", "וְסַמִּי", "עֵינֵיהּ.", "רִבִּי", "יִצְחָק", "בַּר", "מַתָּנָה", "הֲוָה", "מִיסְתַּמֵּיךְ", "בְּרִבִּי", "יוֹחָנָן.", "מַטּוֹן", "צִלְמָא", "דְבוּלֵי.", "אָמַר", "לֵיהּ.", "מָהוּ", "נִיעֲבוֹר", "קוּמוּי.", "אָמַר", "לֵיהּ.", "עֲבוֹר", "קוֹמוֹי", "וְסַמִּי", "עֵינֵיהּ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "הֲוָה", "מִיסְתַּמֵּיךְ", "בְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מַטּוֹן", "לָאַדּוּרֵי", "צִלְמָא.", "אָמַר", "לֵיהּ.", "נָחוּם", "אִישׁ", "קוֹדֶשׁ", "קָדָשִׁים", "עֲבַר", "וְאַתְּ", "לֵית", "אַתְּ", "עֲבַר.", "עֲבוֹר", "קוֹמוֹי", "וְסַמִּי", "עֵינֵיהּ."]

def reports : List Person := [«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»]
def precedent (teacher : Person) := decide (teacher = «rabbi-yehoshua-b-levi»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-isaac-b-mattanah» then decide ((words.drop 22).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "מַתָּנָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["בְּרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 4 = ["בְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 50).take 4 = ["בְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem order  :
    (inPassage «rebbi-isaac-b-mattanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 30).take 3 = ["מַטּוֹן", "צִלְמָא", "דְבוּלֵי."] ∧
     (words.drop 22).take 8 = ["רִבִּי", "יִצְחָק", "בַּר", "מַתָּנָה", "הֲוָה", "מִיסְתַּמֵּיךְ", "בְּרִבִּי", "יוֹחָנָן."]) ∧
    (reports[1]? = some «rabbi-yochanan-b-napacha» ∧ reports.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem precedentOnly  :
    (inPassage «rebbi-isaac-b-mattanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 59).take 9 = ["נָחוּם", "אִישׁ", "קוֹדֶשׁ", "קָדָשִׁים", "עֲבַר", "וְאַתְּ", "לֵית", "אַתְּ", "עֲבַר."]) ∧
    (reports.filter precedent = [«rabbi-yehoshua-b-levi»] ∧ (reports.filter (fun t => !precedent t)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePassageReports
