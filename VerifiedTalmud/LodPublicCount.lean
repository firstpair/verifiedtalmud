import VerifiedTalmud.Catalog
/-! 3:5:9. The discussion raised before Rabbi Abbahu by Rabbi Jacob bar Zavdi mentions Julianus and his brother. The Caesarean answer to the separate question of number puts the first qualifying count at ten. For a gathering short of ten, adding exactly the shortfall satisfies the numerical test and adding any smaller number does not. This does not decide the motive discussed in the example. -/
namespace Talmud.LodPublicCount
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי.", "קִשִּׁיתָהּ", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "לֹא", "כֵן", "אָמַר", "זְעִירָא", "וְרִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "רִבִּי", "יִרְמְיָה", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק.", "נִמְנוּ", "בַּעֲלִיַּית", "בֵּית", "נִתְזָה", "בְלוֹד.", "עַל", "הַתּוֹרָה", "מְנַיִין.", "אִם", "אָמַר", "גּוֹי", "לְיִשְׂרָאֵל", "לַעֲבוֹר", "עַל", "אַחַת", "מִכָּל", "מִצְוֹת", "הָאֲמוּרוֹת", "בַּתּוֹרָה", "חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים", "יַעֲבוֹר", "וְאַל", "יֵיהָרֵג.", "הָדָא", "דְתֵימַר", "בֵּינוֹ", "לְבֵין", "עַצְמוֹ.", "אֲבָל", "בְּרַבִּים", "אֲפִילוּ", "עַל", "מִצְוָה", "קַלָּה", "אַל", "יִשְׁמַע", "לוֹ.", "כְּגוֹן", "פַּפּוֹס", "וְלוּלְיָינוּס", "אָחִיו", "שֶׁנָּתְנוּ", "לָהֶן", "מַיִם", "בִּכְלִי", "זְכוּכִית", "צְבוּעָה", "וְלֹא", "קִיבְּלוּ", "מֵהֶן.", "אָמַר.", "לֹא", "אִיתְכַּוֵון", "מְשַׁמַּדְּתְהוֹן", "אֶלָּא", "מִגְבֵּי", "אַרְנוֹנִין.", "כַּמָּה", "הֵן", "רַבִּים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "עֲשָׂרָה.", "דִּכְתִיב", "וְנִקְדַּשְׁתִּי", "בְּתוֹךְ", "בְּנֵי", "יִשְׂרָאֵל."]

def publicCase (n : Nat) := 10 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 1).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי."]) else
  if p = «rabbi-abahu» then decide ((words.drop 7).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «julianus» then decide ((words.drop 72).take 1 = ["וְלוּלְיָינוּס"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «julianus» = true ∧
     (words.drop 70).take 4 = ["כְּגוֹן", "פַּפּוֹס", "וְלוּלְיָינוּס", "אָחִיו"] ∧
     (words.drop 90).take 7 = ["כַּמָּה", "הֵן", "רַבִּים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "עֲשָׂרָה."]) ∧
    ((¬publicCase n ∧ publicCase (n+1)) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold publicCase
  omega

theorem consequence (n k : Nat) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «julianus» = true ∧
     (words.drop 56).take 7 = ["הָדָא", "דְתֵימַר", "בֵּינוֹ", "לְבֵין", "עַצְמוֹ.", "אֲבָל", "בְּרַבִּים"] ∧
     (words.drop 96).take 1 = ["עֲשָׂרָה."]) ∧
    (n < 10 → (publicCase (n + k) ↔ 10 - n ≤ k)) := by
  refine ⟨by decide, ?_⟩
  unfold publicCase
  omega

end Talmud.LodPublicCount
