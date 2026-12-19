import VerifiedTalmud.Catalog
/-! 5:6:1. After one writ to the first woman, encode the need for a further writ first and for ḥalitza second. A writ to the second woman leaves ḥalitza necessary. Release completes the process. In the listed adult cases both a writ and release are required. The separate question concerning a minor under Rebbi’s view is left open. -/
namespace Talmud.TwoWidowsAfterOneWrit
open Catalog

def words : List String := ["משנה:", "גֵּט", "לְזוֹ", "וְגֵט", "לְזוֹ", "צְרִיכוֹת", "הִימֶּינּוּ", "חֲלִיצָה.", "גֵּט", "לְזוֹ", "וּבָעַל", "לְזוֹ", "צְרִיכָה", "גֶט", "וַחֲלִיצָה.", "גֵּט", "לְזוֹ", "וּמַאֲמָר", "לְזוֹ", "צְרִיכָה", "גֵט", "וַחֲלִיצָה.", "גֵּט", "לְזוֹ", "וְחָלַץ", "לְזוֹ", "אֵין", "אַחַר", "חֲלִיצָה", "כְּלוּם."]

def context5s6p2 : List String := ["הלכה:", "כֵּיצַד", "עָשָׂה", "מַאֲמָר", "כול׳.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מַהוּ", "לְמַאֲמָרוֹ", "שֶׁיְּהֵא", "מַאֲמָר", "לְבֵן", "תֵּשַׁע.", "בִּיאַת", "גָּדוֹל", "גּוֹמְרָתוֹ", "מַאֲמָרוֹ", "קוֹנֶה", "וּמְשַׁיֵיר.", "בִּיאַת", "קָטָן", "גּוֹמֶרֶת", "מַאֲמָרוֹ", "קוֹנֶה", "וּמְשַׁיֵיר.", "מַה", "בֵּין", "בִּיאָתוֹ", "לְמַאֲמָרוֹ.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "מַה", "בֵּין", "מַאֲמָרוֹ", "שֶׁלַּגָּדוֹל", "לְמַאֲמָרוֹ", "שֶׁלַּקָּטָן.", "שְׁמוּאֵל", "אָמַר.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "עָשׂוּ", "בִיאַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּמַאֲמָר", "בְּגָדוֹל.", "וּכְמַה", "דְאַתְּ", "אָמַר.", "עָשׂוּ", "בִיאַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּמַאֲמָר", "בְּגָדוֹל.", "וְדִכְוָותָהּ", "נַעֲשֵׂית", "חֲלִיצַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּמַאֲמָר", "בְּגָדוֹל.", "וְרַבָּנִן", "אָמְרֵי.", "אֵין", "חֲלִיצַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּלוּם.", "וְלָמָּה", "עָשׂוּ", "בִיאַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּמַאֲמָר", "בְּגָדוֹל.", "שֶׁכֵּן", "בִּיאָה", "בְגָדוֹל", "קוֹנָה", "בֵּין", "לְדַעַת", "בֵּין", "שֶׁלֹּא", "לְדַעַת.", "נַעֲשֵׂית", "חֲלִיצַת", "בֶּן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּגֵט", "בְּגָדוֹל.", "וַחֲלִיצָה", "בְגָדוֹל", "אֵינָהּ", "פּוֹטֶרֶת", "אֶלָּא", "לְדַעַת."]
inductive Next where | writ | union | declaration | release
def remaining : Next → Bool × Bool
  | .writ => (false,true)
  | .union | .declaration => (true,true)
  | .release => (false,false)
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context5s6p2.drop 5).take 3 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי"]) else
  false

theorem textualCase  :
    ((words.drop 1).take 4 = ["גֵּט", "לְזוֹ", "וְגֵט", "לְזוֹ"] ∧
     (words.drop 22).take 4 = ["גֵּט", "לְזוֹ", "וְחָלַץ", "לְזוֹ"]) ∧
    (remaining .writ = (false,true) ∧ remaining .release = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 4 = ["גֵּט", "לְזוֹ", "וּבָעַל", "לְזוֹ"] ∧
     (words.drop 15).take 4 = ["גֵּט", "לְזוֹ", "וּמַאֲמָר", "לְזוֹ"]) ∧
    (((context5s6p2.drop 14).take 2 = ["בִּיאַת", "גָּדוֹל"]) ∧ (remaining .union = remaining .declaration ∧ remaining .declaration = (true,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWidowsAfterOneWrit
