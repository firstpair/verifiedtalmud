import VerifiedTalmud.Catalog
/-! 6:4:5–6. The flag marks a woman whom he himself violated or seduced. The flag marks a betrothal that preceded the appointment. The passage applies the same to a minor. -/
namespace Talmud.HighPriestAndTheMinor
open Catalog

def paragraph5 : List String := ["אֲנוּסָתוֹ", "וּמְפוּתָּתוֹ", "לֹא", "יִכְנוֹס", "וְאִם", "כָּנַס", "אֵין", "מוֹצִיאִין", "מִיָּדוֹ.", "אֲנוּסַת", "חֲבֵירוֹ", "וּמְפוּתַּת", "חֲבֵירוֹ", "לֹא", "יִכְנוֹס", "וְאִם", "כָּנַס", "מוֹצִיאִין", "מִיָּדוֹ.", "לֹא", "יִשָּׂא", "אֶת", "הַקְּטַנָּה", "אֲבָל", "נוֹשֵׂא", "אֶת", "הַמְּמָאֶנֶת.", "וּמְמָאֶנֶת", "לֹא", "כִקְטַנָּה", "הִיא.", "מִמְתִּינִין", "לָהּ", "עַד", "שֶׁתַּגְדִּיל."]
def paragraph6 : List String := ["אֵירַס", "אֶת", "הָאַלְמָנָה", "וְנִתְמַנָּה", "לִהְיוֹת", "כֹּהֵן", "גָּדוֹל", "יִכְנוֹס.", "וְדִכְוָותָהּ", "אֵירַס", "אֶת", "הַקְּטַנָּה", "וְנִתְמַנָּה", "לִהְיוֹת", "כֹּהֵן", "גָּדוֹל", "יִכְנוֹס.", "קוֹרֵא", "אֲנִי", "עָלֶיהָ", "אִשָּׁה.", "לֹא", "קְטַנָּה."]

def words : List String := paragraph5 ++ paragraph6
abbrev removed (ownVictim : Bool) := !ownVictim
abbrev mayComplete (betrothedBeforeAppointment : Bool) := betrothedBeforeAppointment

theorem textualCase (o : Bool) :
    ((words.drop 0).take 9 = ["אֲנוּסָתוֹ", "וּמְפוּתָּתוֹ", "לֹא", "יִכְנוֹס", "וְאִם", "כָּנַס", "אֵין", "מוֹצִיאִין", "מִיָּדוֹ."] ∧
     (words.drop 15).take 4 = ["וְאִם", "כָּנַס", "מוֹצִיאִין", "מִיָּדוֹ."]) ∧
    (removed o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    ((words.drop 35).take 8 = ["אֵירַס", "אֶת", "הָאַלְמָנָה", "וְנִתְמַנָּה", "לִהְיוֹת", "כֹּהֵן", "גָּדוֹל", "יִכְנוֹס."]) ∧
    (mayComplete true = true ∧ (mayComplete b = false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HighPriestAndTheMinor
