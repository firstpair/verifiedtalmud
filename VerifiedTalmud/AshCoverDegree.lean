import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:1:8-9. The discussion allows incomplete ash covering and asks the scope of Rabbi Hiyya’s permission after renewed burning.
MODEL: Represent covering by portions of a positive total, and compare a retrospective reading with its disputed extension. The second flag is renewed burning and the third denotes completed use.
-/
namespace Talmud.AshCoverDegree
open Catalog

def test (v : Person) (e r b : Prop) (n x : Nat) := v=«rabbi-chiyya» ∧ (0<x ∧ x≤n ∧ (r → b ∨ e))

def attribution8 : List String := ["הַגּוֹרֵף.", "עַד", "שֶׁיִּגְרוּף", "כָּל", "צָרְכּוֹ.", "מִן", "מַה", "דְתַנֵּי.", "הַגּוֹרֵף", "צָרִיךְ", "לְחַטֵּט", "בְּיָד.", "הָדָא", "אָמְרָה.", "עַד", "שֶׁיִּגְרוּף", "כָּל", "צוֹרְכּוֹ.", "וְהַקּוֹטֵם.", "עַד", "שֶׁיִּקְטוֹם", "כָּל", "צוֹרְכּוֹ.", "מִן", "מַה", "דְתַנֵּי.", "מְלַבֶּה", "עָלֶיהָ", "נְעוֹרֶת", "שֶׁלְּפִשְׁתָּן.", "הָדָא", "אָמְרָה.", "אֲפִילוּ", "לֹא", "קִטֵּם", "כָּל", "צוֹרְכּוֹ.", "וֵיי", "דָא", "אָמְרָה", "דָא.", "יוּם", "טוֹב", "שֶׁחָל", "לִהְיוֹת", "עֶרֶב", "שַׁבָּת.", "אָמַר", "רִבִּי", "שִׁיָין.", "מְלַבֶּה", "עָלֶיהָ", "נְעוֹרֶת", "שֶׁלְּפִשְׁתָּן."]
def attribution9 : List String := ["קְטָמָהּ", "וְנִתְלַבָּת", "מָהוּ.", "רִבִּי", "חִיָיה", "רוֹבָא", "עָלָה", "לָבֵיתוֹ", "וְהוֹרֵי.", "מוּתָּר.", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "זְעִירָא", "וְרִבִּי", "הוֹשַׁעְיָה", "וְרִבִּי", "חֲנַנְיָה", "חֲבֵרֵיהוֹן", "דְּרַבָּנִן.", "לִיבָּה.", "לְשֶׁעָבַר.", "עָבַר", "רִבִּי", "אִמִּי", "וְאִידְרוֹן", "חֲבֵרַיָיא", "בְעוֹן", "מַחֲזִיר", "עֲלֵיהּ.", "אֲמַר", "לוֹן", "רִבִּי", "חֲנַנְיָה", "חֲבֵרֵיהוֹן", "דְּרַבָּנִן.", "מִן", "דַּהֲוָה", "עוֹבְדְא", "הֲוָה", "עוֹבְדְא.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "סִיסַרְטַיי.", "לָכֵן", "צְרִיכָה", "לָבֹה.", "אָמַר", "רִבִּי", "מָנָא.", "אָנָא", "קַשִׁיָיתָהּ", "קוֹמֵי", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "פַּפַּי.", "אִין", "תֵּימַר.", "לְשֶׁעָבַר.", "אֲפִילוּ", "לֹא", "בִישֵּׁל", "עָלֶיהָ", "כַּתְּחִילָּה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-ashian» then decide ((attribution8.drop 48).take 2 = ["רִבִּי", "שִׁיָין."]) else
  if p = «rav-zera» then decide ((attribution9.drop 11).take 3 = ["קוֹמֵי", "רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-oshaya» then decide ((attribution9.drop 14).take 2 = ["וְרִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rebbi-hananiah-the-colleague-of-the-rabbis» then decide ((attribution9.drop 11).take 9 = ["קוֹמֵי", "רִבִּי", "זְעִירָא", "וְרִבִּי", "הוֹשַׁעְיָה", "וְרִבִּי", "חֲנַנְיָה", "חֲבֵרֵיהוֹן", "דְּרַבָּנִן."]) else
  if p = «rabbi-ammi» then decide ((attribution9.drop 23).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-shmuel-b-sustrai» then decide ((attribution9.drop 42).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "סִיסַרְטַיי."]) else
  if p = «mana-stove» then decide ((attribution9.drop 50).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «abba-son-of-pappi-berakhot» then decide ((attribution9.drop 55).take 5 = ["רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "פַּפַּי."]) else
  false

theorem criterion (r b : Prop) (n x : Nat) :
    (participant «rebbi-ashian» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-shmuel-b-sustrai» = true ∧
     participant «mana-stove» = true ∧
     participant «abba-son-of-pappi-berakhot» = true) ∧
    (test «rabbi-chiyya» True r b n x ∧ ¬test «rabbi-chiyya» False r b n x ↔ 0<x ∧ x≤n ∧ r ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (e b : Prop) (n x : Nat) (h : 0<x) (q : x<n) :
    (participant «rebbi-ashian» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-shmuel-b-sustrai» = true ∧
     participant «mana-stove» = true ∧
     participant «abba-son-of-pappi-berakhot» = true) ∧
    (test «rabbi-chiyya» e True b n x ↔ test «rabbi-chiyya» e True b n n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AshCoverDegree
