import VerifiedTalmud.Catalog
/-! 1:6:1–3. The flags record impurity of the Sanctuary or its holy things and intent. For the unintentional the goat only suspends. The flags record a sin punished by extirpation and one punished by death at the hands of a court. The minor ones, positive commandments and prohibitions, are neither. -/
namespace Talmud.InnerGoatAndGoatSentAway
open Catalog

def paragraph1 : List String := ["משנה:", "וְעַל", "זְדוֹן", "טוּמְאַת", "מִקְדָּשׁ", "וָקֳדָשָׁיו", "שָׁעִיר", "הַנַּעֲשֶׁה", "בִפְנִים", "וְיוֹם", "הַכִּפּוּרִים", "מְכַפֵּר.", "וְעַל", "שְׁאָר", "עֲבֵירוֹת", "שֶׁבַּתּוֹרָה", "הַקַּלּוֹת", "וְהַחֲמוּרוֹת", "הַזְּדוֹנוֹת", "וְהַשְּׁגָגוֹת", "הוֹדַע", "וְלֹא", "הוֹדַע", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה", "כְּרִיתוֹת", "וּמִייתוֹת", "בֵּית", "דִּין", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "מְכַפֵּר:"]
def paragraph2 : List String := ["הלכה:", "וְעַל", "זְדוֹן", "טוּמְאַת", "מִקְדָּשׁ", "כול׳.", "הָדָא", "הִיא", "מְכַפֵּר", "עַל", "הַזְּדוֹנוֹת", "וְתוֹלֶה", "עַל", "הַשְׁגָגוֹת."]
def paragraph3 : List String := ["לֹא", "הֵן", "קַלּוֹת", "לֹא", "תַעֲשֶׂה.", "לֹא", "הֵן", "חֲמוּרוֹת", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית", "דִּין.", "אָמַר", "רַב", "יְהוּדָה.", "כֵּינִי", "מַתְנִיתָא.", "הַקַּלּוֹת", "וְהַחֲמוּרוֹת.", "אוֹתָן", "הַקַּלּוֹת", "בֵּין", "שֶׁעֲשָׂאָן", "בְּזָדוֹן", "בֵּין", "שֶׁעֲשָׂאָן", "בִּשְׁגָגָה.", "אוֹתָן", "הַזְּדוֹנוֹת", "בֵּין", "שֶׁנִּתְוַודָּע", "לוֹ", "בָהֶן", "בֵּין", "שֶׁלֹּא", "נִתְוַודָּע", "לוֹ", "בָהֶן.", "אֵילּוּ", "הֵן", "קַלּוֹת.", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה.", "חֲמוּרוֹת", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית", "דִּין.", "כְּשֵׁם", "שֶׁהַשָּׂעִיר", "הַנַּעֲשֶׂה", "בִפְנִים", "מְכַפֵּר", "עַל", "הַזְּדוֹנוֹת", "וְתוֹלֶה", "עַל", "הַשְׁגָגוֹת.", "אַף", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "כֵּן."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev innerGoatAtones (sanctuaryImpurity intentional : Bool) := sanctuaryImpurity && intentional
abbrev severe (extirpation courtDeath : Bool) := extirpation || courtDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 59).take 3 = ["אָמַר", "רַב", "יְהוּדָה."]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 10 = ["וְעַל", "זְדוֹן", "טוּמְאַת", "מִקְדָּשׁ", "וָקֳדָשָׁיו", "שָׁעִיר", "הַנַּעֲשֶׁה", "בִפְנִים", "וְיוֹם", "הַכִּפּוּרִים"]) ∧
    (innerGoatAtones s i = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (k d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 54).take 4 = ["חֲמוּרוֹת", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית"]) ∧
    (severe k d = false ↔ k = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.InnerGoatAndGoatSentAway
