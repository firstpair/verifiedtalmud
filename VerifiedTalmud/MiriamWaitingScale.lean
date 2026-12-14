import VerifiedTalmud.Catalog
/-! 1:9:2. Treat the one hour as a fixed twenty-fourth of a day for this calculation alone. The passage does not require that reading of shaʿah. If the first wait is any positive interval shorter than a day, the second exceeds seven such intervals. Use a common integer unit. -/
namespace Talmud.MiriamWaitingScale
open Catalog

def words : List String := ["הלכה:", "וְכֵן", "לְעִנְיַין", "הַטּוֹבָה.", "מִרְיָם", "הִמְתִּינָה", "לְמֹשֶׁה", "שָׁעָה", "אַחַת.", "שֶׁנֶּאֱמַר", "וַתֵּתַצַּב", "אֲחוֹתוֹ", "מֵרָחוֹק", "וגו׳.", "לְפִיכָךְ", "נִתְעַכְּבוּ", "לָהּ", "יִשְׂרָאֵל", "שִׁבְעַת", "יָמִים", "בַּמִּדְבָּר.", "שֶׁנֶּאֱמַר.", "וְהָעָם", "לֹא", "נָסַע", "עַד", "הֵאָסֵף", "מִרְיָם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "פָּסוּק", "זֶה", "בְּרוּחַ", "הַקּוֹדֶשׁ", "נֶאֱמַר.", "וַתֵּתַצַּב", "אֲחוֹתוֹ.", "רָאִיתִי", "אֶת", "יי", "נִצָּב", "עַל", "הַמִּזְבֵּחַ.", "אֲחוֹתוֹ.", "אֱמוֹר", "לַחָכְמָה", "אֲחוֹתִי", "אָתְּ.", "מֵרָחוֹק.", "מֵרָחוֹק", "יי", "נִרְאָה", "לִי.", "לְדֵעָה.", "כִּי", "מָלְאָה", "הָאָרֶץ", "דֵיעָה", "אֶת", "יי.", "מַה", "יֵעָשֶׂה", "לוֹ.", "כִּי", "לֹא", "יַעֲשֶׂה", "יי", "אֱלֹהִים", "דָּבָר", "כִּי", "אִם", "גָּלָה", "סוֹדוֹ", "אֶל", "עֲבָדָיו", "הַנְּבִיאִים."]

def waitUnits (days unitsPerDay : Nat) := days * unitsPerDay

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 4).take 1 = ["מִרְיָם"]) else
  if p = «moses» then decide ((words.drop 6).take 1 = ["לְמֹשֶׁה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["מִרְיָם", "הִמְתִּינָה", "לְמֹשֶׁה", "שָׁעָה", "אַחַת."] ∧
     (words.drop 15).take 6 = ["נִתְעַכְּבוּ", "לָהּ", "יִשְׂרָאֵל", "שִׁבְעַת", "יָמִים", "בַּמִּדְבָּר."]) ∧
    (waitUnits 7 24 = 168) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h day : Nat) :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 2 = ["שָׁעָה", "אַחַת."] ∧
     (words.drop 18).take 3 = ["שִׁבְעַת", "יָמִים", "בַּמִּדְבָּר."]) ∧
    (0 < h → h < day → 7*h < waitUnits 7 day) := by
  refine ⟨by decide, ?_⟩
  unfold waitUnits
  omega

end Talmud.MiriamWaitingScale
