import VerifiedTalmud.Catalog
/-! 2:2:7. For the exceptional hearing Rabbi Yose requires witnesses and dispenses with the warning. In the two-condition model, only a case with witnesses and no warning distinguishes the tests. Dispensing with warning never admits a case without witnesses. Adding a warning does not change the exceptional test. -/
namespace Talmud.ExceptionalHearingEvidence
open Catalog

def words : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "שָׁמַעְתִּי", "שֶׁעוֹנְשִׁין", "שֶׁלֹּא", "כַהֲלָכָה", "וְעוֹנְשִׁין", "שֶׁלֹּא", "כַתּוֹרָה.", "עַד", "אֵיכָן.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי", "אָמַר.", "עַד", "כְּדֵי", "זִימְזוּם.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "בָּעֵדִים.", "אֲבָל", "לֹא", "בְהַתְרָיָיה.", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁיָּצָא", "לַדֶּרֶךְ", "רָכוּב", "עַל", "סוּסוֹ", "בַּשַּׁבָּת.", "וְהֵבִיאוּהוּ", "לְבֵית", "דִּין", "וּסְקָלוּהוּ.", "וַהֲלֹא", "שְׁבוּת", "הָיָית.", "אֶלָּא", "שֶׁהָיְתָה", "הַשָּׁעָה", "צְרִיכָה", "לָכֵן.", "שׁוּב", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁיָּצָא", "לַדֶּרֶךְ", "וִאִשְׁתּוֹ", "עִמּוֹ.", "וּפָנָה", "לַאֲחוֹרֵי", "הַגָּדֵר", "וְעָשָׂה", "צְרָכָיו", "עִמָּהּ.", "וְהֶבִיאוּהוּ", "לְבֵית", "דִּין", "וְהִלְקוּהוּ.", "וַהֲלֹא", "אִשְׁתּוֹ", "הָיָית.", "אֶלָּא", "שֶׁנָּהַג", "עַצְמוֹ", "בַבִּיזָּיוֹן."]

def hearing (requiresWarning witnesses warning : Bool) := witnesses && (!requiresWarning || warning)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 23).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (w a : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 23).take 7 = ["רִבִּי", "יוֹסֵה", "אוֹמֵר.", "בָּעֵדִים.", "אֲבָל", "לֹא", "בְהַתְרָיָיה."]) ∧
    (hearing false w a ≠ hearing true w a ↔ w = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (w a : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 4 = ["בָּעֵדִים.", "אֲבָל", "לֹא", "בְהַתְרָיָיה."]) ∧
    (hearing false false a = false ∧ hearing false w a = hearing false w true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.ExceptionalHearingEvidence
