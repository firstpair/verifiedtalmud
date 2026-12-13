import VerifiedTalmud.Catalog
/-! 1:1:5. In Rabbi Zeira’s comparison the calf matured the previous day, while the egg was completed the day it was laid. Despite the common festival date only the calf meets the earlier-completion test. A festival date distinguishes two different completion times by this test precisely when it falls after the first and no later than the second. -/
namespace Talmud.ZeiraOnReadinessBeforeBirth
open Catalog

def words : List String := ["עֵגֶל", "שֶׁנּוֹלַד", "בְּיוֹם", "טוֹב", "מוּתָּר.", "שֶׁהוּא", "מַתִּיר", "עַצְמוֹ", "לַשְּׁחִיטָה.", "רִבִּי", "זְעוּרָה", "בָעֵי.", "מְעַתָּה", "מִדְבָּרִית", "תְּהֵא", "מוּתֶּרֶת.", "שֶׁהִיא", "מַתֶּרֶת", "עַצְמָהּ", "בַּשְּׁחִיטָה.", "צְבִיָיה", "תְּהֵא", "מוּתֶּרֶת.", "שֶׁהִיא", "מַתֶּרֶת", "עַצְמָהּ", "בַּשְּׁחִיטָה.", "חָזַר", "רִבִּי", "זְעוּרָה", "וְאָמַר.", "עֵגֶל", "מֵאֶתְמוֹל", "הוּא", "גוֹמֵר.", "בְּרַם", "הָכָא.", "בּוֹ", "ביּוֹם", "נִגְמְרָה", "בוֹ", "בַיּוֹם", "נוֹלְדָה.", "אָמַר", "רִבִּי", "בָּא.", "אַתְיָיא", "כְמָאן", "דְּאָמַר.", "הַבְּהֵמָה", "יוֹלֶדֶת", "לַחֳדָשִׁים", "מְקוּטְעִין.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "בְּהֵמָה", "יוֹלֶדֶת", "לַחֳדָשִׁים", "מְסוּיָימִין.", "הַגַּע", "עַצְמָךְ", "שֶׁסִּיֵים", "אֵימָתַי", "עָלָה", "עָלֶיהָ", "זָכָר.", "גּוֹזָל", "שֶׁנּוֹלָד", "בְּיוֹם", "טוֹב", "מוּתָּר.", "שֶׁהוּא", "מַתִּיר", "עַצְמוֹ", "בַשְּׁחִיטָה.", "לֹא", "כֵן", "תַּנֵּי.", "בֵּיצִים", "שֶׁרִיקִימוּ.", "גּוֹזָלִים", "שֶׁלֹּא", "הֶעֱלוּ", "עֲלֵיהֶן", "כְּנָפַיִם", "אֲסוּרִין", "מִשּׁוּם", "שֶׁקֶץ.", "וְאֵין", "לוֹקִים", "עֲלֵיהֶן", "מִשּׁוּם", "נְבֵילָה.", "וְאָמַר", "רִבִּי", "חַגַּי.", "וִאֲפִילוּ", "שְׁחָטָן.", "אָמַר", "רִבִּי", "אָבוּן.", "תִּיפְתָּר", "בְּאִילִּין", "דְּנָפְקִין", "וְכַנְפֵיהוֹן", "עֲלֵיהוֹן."]

def ready (formed festival : Nat) := formed < festival

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  false

theorem textualCase (c e d : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 31).take 4 = ["עֵגֶל", "מֵאֶתְמוֹל", "הוּא", "גוֹמֵר."] ∧
     (words.drop 37).take 6 = ["בּוֹ", "ביּוֹם", "נִגְמְרָה", "בוֹ", "בַיּוֹם", "נוֹלְדָה."]) ∧
    (c + 1 = d → e = d → ready c d ∧ ¬ ready e d) := by
  refine ⟨by decide, ?_⟩
  unfold ready
  omega

theorem consequence (c d e : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 8 = ["חָזַר", "רִבִּי", "זְעוּרָה", "וְאָמַר.", "עֵגֶל", "מֵאֶתְמוֹל", "הוּא", "גוֹמֵר."] ∧
     (words.drop 35).take 8 = ["בְּרַם", "הָכָא.", "בּוֹ", "ביּוֹם", "נִגְמְרָה", "בוֹ", "בַיּוֹם", "נוֹלְדָה."]) ∧
    ((ready c d ∧ ¬ ready e d) ↔ c < d ∧ d ≤ e) := by
  refine ⟨by decide, ?_⟩
  unfold ready
  omega

end Talmud.ZeiraOnReadinessBeforeBirth
