import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:7:4. Zeira answers the analogy to a firstborn. On Judah’s rule a father alive at the relevant succession blocks a later claim through this route.
MODEL: Distinguish a fixed test at succession from a hypothetical retest at a later date, assuming a qualifying marriage.
-/
namespace Talmud.MissedSuccession
open Catalog

def inherits (v : Person) (death opening review : Nat) :=
  death ≤ if v=«rabbi-yehudah-b-ilai» then opening else review

def attribution4 : List String := ["רִבִּי", "יִצְחָק", "בַּר", "טֵבֶלֵיי", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "טַעֲמָא", "דְרִבִּי", "יְהוּדָה", "וְהָיָה", "הַבְּכוֹר", "אֲשֶׁר", "תֵּלֵד.", "מַקִּישׁוֹ", "לַבְּכוֹר.", "מַה", "הַבְּכוֹר", "אֵינוֹ", "יוֹרֵשׁ", "בְּחַיֵי", "אָבִיו", "אַף", "זֶה", "אֵינוֹ", "יוֹרֵשׁ", "בְּחַיֵי", "אָבִיו.", "אִי", "מַה", "בְּכוֹר", "יוֹרֵשׁ", "לְאַחַר", "מִיתַת", "אָבִיו", "אַף", "זֶה", "יוֹרֵשׁ", "לְאַחַר", "מִיתַת", "אָבִיו.", "אָמַר", "רִבִּי", "זְעוּרָה.", "מִינָהּ.", "מַה", "הַבְּכוֹר", "לֹא", "יוֹרֵשׁ", "בְּשָׁעָה", "שֶׁהוּא", "רָאוּי", "לֵירֵשׁ", "אַף", "זֶה", "אֵינוֹ", "יוֹרֵשׁ", "בְּשָׁעָה", "שֶׁהוּא", "רָאוּי", "לֵירֵשּׁ.", "עוֹד", "אֵינוֹ", "יוֹרֵשׁ.", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרִבִּי", "יְהוּדָה.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "רִבִּי", "אַבָּהוּ", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "זִימְנִין", "סַגִּין", "יָתְבִית", "קוֹמֵי", "רִבִּי", "הוֹשַׁעְיָה", "וְלֹא", "שָׁמְעִית", "מִינֵּיהּ", "הָדָא", "מִילְתָא.", "אָמַר", "לֵיהּ.", "וְלֵית", "בַּר", "נַשׁ", "דּוּ", "שָׁמֵע", "מִילָּה", "וְלֵית", "חַבְרֵיהּ", "שְׁמִיעַ", "לֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «isaac-bar-tevelai» then decide ((attribution4.drop 0).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "טֵבֶלֵיי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 4).take 3 = ["בְשֵׁם", "רִבִּי", "לָעְזָר."]) else
  if p = «rav-zera» then decide ((attribution4.drop 42).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rebbi-abba-b-kahana» then decide ((attribution4.drop 64).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((attribution4.drop 68).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((attribution4.drop 72).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution4.drop 77).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-abahu» then decide ((attribution4.drop 85).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-oshaya» then decide ((attribution4.drop 89).take 3 = ["בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 96).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem disagreement (d o r : Nat) :
    (participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((d≤r ∧ ¬inherits «rabbi-yehudah-b-ilai» d o r) ↔ o<d ∧ d≤r) := by
  refine ⟨by decide, ?_⟩
  simp [inherits]; omega

theorem permanence (d o : Nat) :
    (participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((∃ r, o≤r ∧ inherits «rabbi-yehudah-b-ilai» d o r) ↔ d≤o) := by
  refine ⟨by decide, ?_⟩
  simp [inherits]
  exact fun _ => ⟨o,Nat.le_refl o⟩

theorem ambiguity (o r : Nat) (h : o<r) :
    (participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (∃ d e, d≤r ∧ e≤r ∧ inherits «rabbi-yehudah-b-ilai» d o r ∧
      ¬ inherits «rabbi-yehudah-b-ilai» e o r) := by
  refine ⟨by decide, ?_⟩
  exact ⟨o,r,by omega,by omega,by simp [inherits],by simp [inherits,h]⟩

end Talmud.MissedSuccession
