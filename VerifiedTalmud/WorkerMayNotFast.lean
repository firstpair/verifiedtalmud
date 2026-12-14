import VerifiedTalmud.Catalog
/-! 7:3:5–6. Rank the two kinds of work. What is forbidden for the lesser is forbidden for the greater. The flags mark the heave of the tithe and the second tithe. Rav Ḥiyya bar Ashi reports it in Rav’s name. -/
namespace Talmud.WorkerMayNotFast
open Catalog

def paragraph5 : List String := ["רִבִּי", "יוֹחָנָן", "אֲזַל", "לְחַד", "אֲתַר", "אַשְׁכַּח", "סַפְרָא", "אַיַינֵיס", "אֲמַר", "לָהוּ", "מַהוּ", "כֵן.", "אָמְרוּ", "לֵיהּ", "צַיָים.", "אָמַר", "לֵיהּ", "אָסִיר", "לָךְ.", "וּמַה", "אִם", "מְלַאכְתּוֹ", "שֶׁל", "בָּשָׂר", "וְדָם", "אַתְּ", "אָמַר", "אָסוּר", "מְלַאכְתּוֹ", "שֶׁל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לֹא", "כָל", "שֶׁכֵּן."]
def paragraph6 : List String := ["רַב", "חִיָיא", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב", "תְּנַיי", "בֵּית", "דִּין", "שֶׁתְּהֵא", "תְרוּמַת", "מַעֲשֵׂר", "מִשֶּׁל", "פּוֹעֵל", "וּמַעֲשֵׂר", "שֵׁנִי", "מִשֶּׁל", "בַּעַל", "הַבַּיִת."]

def words : List String := paragraph5 ++ paragraph6
abbrev workerPays (heaveOfTithe secondTithe : Bool) := heaveOfTithe && !secondTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוֹחָנָן"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 37).take 3 = ["חִיָיא", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 40).take 2 = ["בְשֵׁם", "רַב"]) else
  false

theorem textualCase (human divine : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 7 = ["מְלַאכְתּוֹ", "שֶׁל", "בָּשָׂר", "וְדָם", "אַתְּ", "אָמַר", "אָסוּר"]) ∧
    (human < divine → ¬ (divine ≤ human)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 9 = ["שֶׁתְּהֵא", "תְרוּמַת", "מַעֲשֵׂר", "מִשֶּׁל", "פּוֹעֵל", "וּמַעֲשֵׂר", "שֵׁנִי", "מִשֶּׁל", "בַּעַל"]) ∧
    (workerPays t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.WorkerMayNotFast
