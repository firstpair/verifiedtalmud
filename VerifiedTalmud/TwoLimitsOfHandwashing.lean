import VerifiedTalmud.Catalog
/-! 8:2:10. The traditions naming Rabbi Ḥiyya bar Abba and Rav contrast terumah and ordinary food. If the knuckles are reached before the wrist, the wrist requirement entails the knuckle requirement. In a measurement from the fingertips, washing meets the ordinary-food limit alone exactly from the knuckles up to but short of the wrist. -/
namespace Talmud.TwoLimitsOfHandwashing
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "חִיָיא", "בַּר", "אַבָּא", "וְרִבִּי", "יוֹנָה", "וְרַב", "חִיָיא", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב", "נְטִילַת", "יָדַיִם", "לִתְרוּמָה", "עַד", "הַפֶּרֶק.", "וּלְחוּלִין", "עַד", "קִישְׁרֵי", "אֶצְבְּעוֹתָיו.", "מַיישָׁא", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "מָן", "דַּהֲוָא", "אֲכַל", "עִם", "סַבִּי", "וְלָא", "מַשְׁטַּף", "יָדוֹי", "עָד", "הַפֶּרֶק", "לָא", "הֲוָה", "אֲכַל", "עִימֵּיהּ."]

def reaches (washed limit : Nat) := limit ≤ washed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "אַבָּא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 7).take 2 = ["וְרִבִּי", "יוֹנָה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 9).take 4 = ["וְרַב", "חִיָיא", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 13).take 2 = ["בְשֵׁם", "רַב"]) else
  false

theorem textualCase (knuckles wrist d : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["נְטִילַת", "יָדַיִם", "לִתְרוּמָה", "עַד", "הַפֶּרֶק."] ∧
     (words.drop 20).take 4 = ["וּלְחוּלִין", "עַד", "קִישְׁרֵי", "אֶצְבְּעוֹתָיו."]) ∧
    (knuckles < wrist → reaches d wrist → reaches d knuckles) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (d k w : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 3 = ["לִתְרוּמָה", "עַד", "הַפֶּרֶק."] ∧
     (words.drop 20).take 4 = ["וּלְחוּלִין", "עַד", "קִישְׁרֵי", "אֶצְבְּעוֹתָיו."]) ∧
    ((reaches d k ∧ ¬ reaches d w) ↔ k ≤ d ∧ d < w) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.TwoLimitsOfHandwashing
