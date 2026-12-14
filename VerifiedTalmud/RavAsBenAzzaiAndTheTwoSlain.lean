import VerifiedTalmud.Catalog
/-! 9:2:5–6. The first flag marks a hidden body, the second one lying on top. The old man ruled: not for the lower, which is hidden, nor the upper, which floats. Rav, who called himself the local Ben Azzai, had thought otherwise; he later came before Rebbi. “Your field” and “your harvest” each exclude the hidden; an exclusion after an exclusion includes it. -/
namespace Talmud.RavAsBenAzzaiAndTheTwoSlain
open Catalog

def paragraph5 : List String := ["רַב", "נְחַת", "לְתַמָּן", "אָמַר", "אֲנָא", "הוּא", "בֶּן", "עַזַּאי", "דְּהָכָא.", "אֲתָא", "חַד", "סָב", "שְּׁאַל", "לֵיהּ", "שְּׁנֵי", "הֲרוּגִין", "זֶה", "עַל", "גַּב", "זֶה.", "סְבַר", "שֶׁהֵן", "עוֹרְפִין.", "אֲמַר", "לֵיהּ", "אֵין", "עוֹרְפִין.", "אֲמַר", "לֵיהּ.", "לָמָּה.", "אֲמַר", "לֵיהּ.", "הַתַּחְתּוֹן", "מִשּׁוּם", "טָמוּן", "וְהָעֶלְיוֹן", "מִשּׁוּם", "צָף.", "כַּד", "סְלַק", "לְהָכָא", "אֲתָא", "לְקַמֵּיהּ", "דְּרִבִּי.", "אֲמַר", "לֵיהּ.", "יְאוּת", "אֲמַר", "לָךְ.", "כִּי", "יִמָּצֵא.", "לֹא", "כִי", "יִמָּצְאוּ.", "לֹא", "מִסְתַּבְּרָא", "דְּלָאו", "בָּאֲדָמָה.", "לֹא", "צָף", "עַל", "פְּנֵי", "הַמַּיִם.", "בַּשָּׂדֶה.", "לֹא", "טָמוּן", "בַּגַּל.", "וְתַנֵּיי", "דְבֵית", "רִבִּי", "כֵן."]
def paragraph6 : List String := ["מִחְלְפָא", "שִׁיטַּתּוֹן", "דְּרַבָּנִין.", "תַּמָּן", "אִינּוּן", "אָמְרִין.", "[לְרַבּוֹת", "אֶת", "הַטָּמוּן].", "וְכֹא", "אִינּוּן", "אָמְרִין", "[פְּרָט", "לְטָמוּן].", "תַּמָּן", "שָׂדְךָ", "בְגָלוּי.", "פְּרָט", "לְטָמוּן.", "וּקְצִירְךָ", "בְגָלוּי.", "פְּרָט", "לְטָמוּן.", "מִיעוּט", "אַחַר", "מִיעוּט.", "לְרַבּוֹת", "אֶת", "הַטָּמוּן.", "בְּרַם", "הָכָא", "בָּאֲדָמָה.", "לֹא", "צָף", "עַל", "פְּנֵי", "הַמַּיִם."]

def words : List String := paragraph5 ++ paragraph6
abbrev breakNeck (hidden floating : Bool) : Bool := !hidden && !floating
abbrev includesHidden (exclusions : Nat) : Bool := decide (exclusions ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "נְחַת"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 6).take 2 = ["בֶּן", "עַזַּאי"]) else
  if p = «rabi» then decide ((words.drop 43).take 1 = ["דְּרִבִּי."]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 6 = ["הַתַּחְתּוֹן", "מִשּׁוּם", "טָמוּן", "וְהָעֶלְיוֹן", "מִשּׁוּם", "צָף."]) ∧
    (breakNeck true f = false ∧ breakNeck h true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 94).take 6 = ["מִיעוּט", "אַחַר", "מִיעוּט.", "לְרַבּוֹת", "אֶת", "הַטָּמוּן."]) ∧
    (includesHidden 2 = true ∧ includesHidden 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAsBenAzzaiAndTheTwoSlain
