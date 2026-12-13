import VerifiedTalmud.Catalog
/-! 2:5:2. In the discussion involving Rabbi Zeira and Rabbi Yoḥanan, fruit, rice and vegetables use different events. For hypothetical ordered dates of rooting, one-third maturity and picking, a picking before New Year implies both earlier events were before it. For events spanning New Year, the one-third benchmark agrees with the earlier rooting precisely when maturity precedes the boundary. Otherwise it agrees with the later picking. -/
namespace Talmud.RootingMaturityAndPicking
open Catalog

def words : List String := ["הלכה:", "הָאוֹרֶז", "וְהַדּוֹחָן", "כו׳.", "בְּפֵירוֹת", "הִילְּכוּ", "אַחַר", "שְׁלִישׁ", "וּבְאוֹרֶז", "אַחַר", "הַשְׁרָשָׁה", "וּבְיֶרֶק", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ.", "מְנַיִין", "שֶׁהִילְּכוּ", "בְּפֵירוֹת", "אַחַר", "הַשְּׁלִישׁ.", "מִגָּרְנְךָ", "וּמִיִּקְבֶךָ", "מִגָּרְנְךָ", "וְלֹא", "כָל", "גָּרְנְךָ", "מִיִּקְבֶךָ", "וְלֹא", "כָל", "יִקְבֶךָ.", "מֵעַתָּה", "אֲפִילוּ", "פָּחוֹת", "מִשְּׁלִישׁ.", "אָמַר", "רִבִּי", "זְעִירָא", "כְּתִיב", "עַשֵּׂר", "תְּעַשֵּׂר", "אֶת", "כָּל", "תְּבוּאַת", "זַרְעֶךָ", "דָּבָר", "שֶׁהוּא", "נִזְרַע", "וּמַצְמִיחַ", "יָצָא", "פָּחוֹת", "מִשְּׁלִישׁ", "שֶׁאֵינוֹ", "נִזְרַע", "וּמַצְמִיחַ.", "מֵעַתָּה", "שְׁלִישׁ", "הָרִאשׁוֹן", "לְשֶׁעָבָר", "וּשְׁלִישׁ", "הַשֵּׁינַי", "לָבֹא.", "אָמַר", "רִבִּי", "יוֹחָנָן", "מֵחַג", "הַסּוּכּוֹת", "מַה", "חַג", "הַסּוּכּוֹת", "לָבֹא", "וְאַתְּ", "מְהַלֵּךְ", "בּוֹ", "לְשֶׁעָבָר", "וְאֵילּוּ", "הוֹאִיל", "וְזֶה", "לָבֹא", "אַתְּ", "מְהַלֵּךְ", "בָּהֶן", "לְשֶׁעָבָר."]

def oldYear (event newYear : Nat) := event < newYear

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 35).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (r m p y : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 11 = ["בְּפֵירוֹת", "הִילְּכוּ", "אַחַר", "שְׁלִישׁ", "וּבְאוֹרֶז", "אַחַר", "הַשְׁרָשָׁה", "וּבְיֶרֶק", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ."] ∧
     (words.drop 15).take 5 = ["מְנַיִין", "שֶׁהִילְּכוּ", "בְּפֵירוֹת", "אַחַר", "הַשְּׁלִישׁ."]) ∧
    (r ≤ m → m ≤ p → oldYear p y → oldYear r y ∧ oldYear m y) := by
  refine ⟨by decide, ?_⟩
  unfold oldYear
  omega

theorem consequence (r m p y : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["בְּפֵירוֹת", "הִילְּכוּ", "אַחַר", "שְׁלִישׁ", "וּבְאוֹרֶז", "אַחַר", "הַשְׁרָשָׁה"] ∧
     (words.drop 48).take 6 = ["יָצָא", "פָּחוֹת", "מִשְּׁלִישׁ", "שֶׁאֵינוֹ", "נִזְרַע", "וּמַצְמִיחַ."]) ∧
    (r < y → y ≤ p → ((oldYear m y ↔ oldYear r y) ↔ m < y) ∧ ((oldYear m y ↔ oldYear p y) ↔ y ≤ m)) := by
  refine ⟨by decide, ?_⟩
  unfold oldYear
  omega

end Talmud.RootingMaturityAndPicking
