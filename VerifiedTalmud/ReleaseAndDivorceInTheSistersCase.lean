import VerifiedTalmud.Catalog
/-! 4:9:1. Record the required release and permission for levirate marriage in that order. Keep the subsequent marriage to the sister and the death of that brother fixed. Use Yoḥanan’s reply to Shimon bar Abba. Making the earlier release count as acquisition would make the two histories indistinguishable on the remaining duty. -/
namespace Talmud.ReleaseAndDivorceInTheSistersCase
open Catalog

def words : List String := ["משנה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "וְנָשָׂא", "אָחִיו", "אֶת", "אֲחוֹתָהּ", "וָמֵת", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "וְכֵן", "הַמְגָרֵשׁ", "אֶת", "אִשְׁתּוֹ", "וְנָשָׂא", "אָחִיו", "אֶת", "אֲחוֹתָהּ", "וָמֵת", "הֲרֵי", "זוֹ", "פְטוּרָה."]
def context4s9p2 : List String := ["הלכה:", "וְכֵן", "הַמְגָרֵשׁ", "אֶת", "אִשְׁתּוֹ", "כול׳.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "מַה", "בֵין", "חוֹלֵץ", "מַה", "בֵין", "מְגָרֵשׁ.", "אָמַר", "לֵיהּ.", "מָה", "אַתְּ", "סָבוּר", "חֲלִיצָה", "קִנְיָין.", "אֵינָהּ", "אֶלָּא", "פְטוֹר.", "אֵין", "הָאַחִין", "חַיָיבִין", "עָלֶיהָ", "מִשּׁוּם", "אִשְׁתּוֹ", "שֶׁלַּחוֹלֵץ.", "אֲבָל", "חַיָיבִין", "עָלֶיהָ", "מִשּׁוּם", "אִשְׁתּוֹ", "שֶׁלַּמֵּת."]


inductive History where
  | release | divorce
  deriving DecidableEq
def acquired (h : History) := decide (h = .divorce)
def duty (h : History) := (!acquired h, false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((context4s9p2.drop 6).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context4s9p2.drop 10).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem oneDifference (h : History) :
    ((words.drop 1).take 10 = ["הַחוֹלֵץ", "לִיבִמְתּוֹ", "וְנָשָׂא", "אָחִיו", "אֶת", "אֲחוֹתָהּ", "וָמֵת", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."] ∧
     (words.drop 12).take 11 = ["הַמְגָרֵשׁ", "אֶת", "אִשְׁתּוֹ", "וְנָשָׂא", "אָחִיו", "אֶת", "אֲחוֹתָהּ", "וָמֵת", "הֲרֵי", "זוֹ", "פְטוּרָה."]) ∧
    ((duty h).2 = false ∧ ((duty h).1 = true ↔ h = .release)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem priorAcquisition :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context4s9p2.drop 21).take 8 = ["מָה", "אַתְּ", "סָבוּר", "חֲלִיצָה", "קִנְיָין.", "אֵינָהּ", "אֶלָּא", "פְטוֹר."] ∧
     (words.drop 8).take 3 = ["חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."] ∧
     (words.drop 20).take 3 = ["הֲרֵי", "זוֹ", "פְטוּרָה."]) ∧
    ((duty .release).1 ≠ (duty .divorce).1 ∧ (!acquired .divorce) = (duty .divorce).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReleaseAndDivorceInTheSistersCase
