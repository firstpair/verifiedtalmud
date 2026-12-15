import VerifiedTalmud.Catalog
/-! 1:1:41–42. Rebbi La reports Rebbi Ismael’s verse against the slanderer, and Rebbi Nehemiah compares the talebearer to a trader who carries words from one person to another and back. The flags mark carrying words and doing so in both directions. Rebbi Ḥanina (taken to be Rabbi Ḥanina bar Ḥama, the Jerusalem Talmud’s plain Rebbi Ḥanina) says Scripture reported “I am old” instead of “my master is old” to keep peace. The flags mark speaking for peace and a risk of calumny; the change is made exactly when calumny is at stake. -/
namespace Talmud.CalumnyAndTheTrader
open Catalog

def paragraph41 : List String := ["אַזְהָרָה", "לְלָשׁוֹן", "הָרַע", "מְנַיִין.", "וְנִשְׁמַרְתָּ", "מִכָּל", "דָּבָר", "רָע.", "אָמַר", "רִבִּי", "לָא", "תַּנִּי", "רִבִּי", "יִשְׁמָעֵאל", "לֹא", "תֵלֵךְ", "רָכִיל", "בְּעַמֶּךָ.", "זוּ", "רְכִילוּת", "לָשׁוֹן", "הָרַע.", "תַּנִּי", "רִבִּי", "נְחֶמְיָה", "שֶׁלֹּא", "תְהֵא", "כְּרוֹכֵל", "הַזֶּה", "מַטְעִין", "דְּבָרָיו", "שֶׁל", "זֶה", "לְזֶה", "וּדְבָרָיו", "שֶׁל", "זֶה", "לְזֶה."]
def paragraph42 : List String := ["אָמַר", "רִבִּי", "חֲנִינָא", "בּוֹא", "וּרְאֵה", "כַּמָּה", "קָשֶׁה", "הוּא", "אֲבַק", "לָשׁוֹן", "הָרַע", "שֶׁדִּיבְּרוּ", "הַכְּתוּבִים", "דִּבְרֵי", "בַּדַּאי", "בִּשְׁבִיל", "לְהַטִּיל", "שָׁלוֹם", "בֵּין", "אַבְרָהָם", "לְשָׂרָה.", "וַתִּצְחַק", "שָׂרָה", "בְקִרְבָּהּ", "לֵאמוֹר", "אַחֲרֵי", "בְלוֹתִי", "הָיְתָה", "לִי", "עֶדְנָה", "וַאדֹנִי", "זָקֵן.", "וּלְאַבְרָהָם", "אֶינוֹ", "אוֹמֵר", "כֵּן", "אֶלָּא", "לָמָּה", "זֶה", "צָחֲקָה", "שָׂרָה", "לֵאמוֹר", "הֲאַף", "אָמְנָם", "אֵלֵד", "וַאֲנִי", "זָקַנְתּי.", "וַאדֹּנִי", "זָקֵן", "אֵין", "כְּתִיב", "כַאן", "אֵלֵּא", "וַאֲנִי", "זָקַנְתּי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "בּוֹא", "וּרְאֵה", "כַּמָּה", "הוּא", "קָשֶׁה", "אֲבַק", "לָשׁוֹן", "הָרַע", "שֶׁדִּיבְּרוּ", "הַכְּתוּבִים", "דִּבְרֵי", "בַּדַּאי", "כְּדֵי", "לְהַטִּיל", "שָׁלוֹם", "בֵּין", "יוֹסֵף", "לְאֶחָיו.", "הַהוּא", "דִּכְתִיב", "וַיְצַוּוּ", "אֶת", "יוֹסֵף", "לֵאמֹר", "אָבִיךָ", "צִוָּה", "לִפְנֵי", "מוֹתוֹ", "לֵאמֹר.", "כֹּה", "תֹאמְרוּ", "לְיוֹסֵף", "אָנָּא", "שָׂא", "נָא", "וגוֹ׳.", "וְלָא", "אַשְׁכְּחָן", "דִּפְקַד", "כְּלוּם."]

def words : List String := paragraph41 ++ paragraph42
abbrev rakhil (carriesWords bothWays : Bool) : Bool := carriesWords && bothWays
abbrev changedWords (forPeace calumnyRisk : Bool) : Bool := forPeace && calumnyRisk
abbrev sources : List Person := [«rabbi-ila-jerusalem», «rabbi-yishmael-b-elisha», «rabbi-nehemiyah»]
abbrev peaceTeacher : Person := «rabbi-chanina-b-chama»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 9).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 12).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 23).take 2 = ["רִבִּי", "נְחֶמְיָה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 39).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 25).take 9 = ["שֶׁלֹּא", "תְהֵא", "כְּרוֹכֵל", "הַזֶּה", "מַטְעִין", "דְּבָרָיו", "שֶׁל", "זֶה", "לְזֶה"]) ∧
    (sources = [«rabbi-ila-jerusalem», «rabbi-yishmael-b-elisha», «rabbi-nehemiyah»] ∧ rakhil true true = true ∧ rakhil true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 86).take 6 = ["זָקֵן", "אֵין", "כְּתִיב", "כַאן", "אֵלֵּא", "וַאֲנִי"]) ∧
    (peaceTeacher = «rabbi-chanina-b-chama» ∧ changedWords true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CalumnyAndTheTrader
