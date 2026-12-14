import VerifiedTalmud.Catalog
/-! 5:3:3. The first flag says every member registered was sick or old and could not eat an olive’s volume; the second that qualified members were present. On his explanation the lamb is disqualified only when none could eat. He speaks before Rebbi Yosa, a name the catalog does not settle, who is not modeled. The lamb is disqualified when qualified members were present but it was slaughtered in the name of those unable to eat. -/
namespace Talmud.SlaughteredForThoseWhoCannotEat
open Catalog

def words : List String := ["כֵּיצַד", "שֶׁלֹּא", "לְאוֹכְלָיו.", "שְׁחָטוֹ", "לְשֵׁם", "חוֹלֶה", "לְשֵׁם", "זָקֵן", "שֶׁאֵינָן", "יְכוֹלִין", "לוֹכַל", "כְּזַיִת.", "כֵּיצַד", "שֶׁלֹּא", "לִמְנוּיָיו.", "שְׁחָטוֹ", "לְשֵׁם", "בְּנֵי", "חֲבוּרָה", "אֲחֶרֶת.", "הָדָא", "אָמְרָה.", "שֶׁהַקָּטָן", "יֵשׁ", "לוֹ", "מִינְיָין", "לִפְסוֹל.", "הָדָא", "אָמְרָה.", "הָיָה", "נָתוּן", "בְּדֶרֶךְ", "רְחוֹקָה", "וּשְׁחָטוֹ", "לִשְׁמוֹ", "פָּסוּל.", "הָדָא", "אָמְרָה.", "הָדָא", "מְסַייעָא", "לִדְרוֹמַיי.", "דִּדְרוֹמַיי", "אָמְרִין.", "אֵימוֹרִין", "שֶׁאָבְדוּ", "מְחַשֵּׁב", "לָהֶן", "כְּמִי", "שֶׁהֵן", "קַיָימִין.", "הָדָא", "אָמְרָה.", "שְׁחָטוֹ", "שֶׁתֹּאכַל", "מִמֶּנּוּ", "חֲצִי", "חֲבוּרָתוֹ", "פָּסוּל.", "אָמַר", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "תִּיפְתָּר", "שֶׂהָיוּ", "כוּלָּן", "חוֹלִין.", "אָמַר", "לֵיהּ.", "נִיתְנֵי", "לְשֵׁם", "בְּנֵי", "חֲבוּרָה", "פְסוּלִין.", "אָמַר", "לֵיהּ.", "בְּשֶׁהָיוּ", "שָׁם", "כְּשֵׁירִים", "וּשְׁחָטוֹ", "לְשֵׁם", "פְּסוּלִין."]

abbrev haggaiReading (allSick qualifiedPresent : Bool) := allSick && !qualifiedPresent
abbrev finalReading (forDisqualified qualifiedPresent : Bool) := forDisqualified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 58).take 3 = ["אָמַר", "רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 64).take 4 = ["תִּיפְתָּר", "שֶׂהָיוּ", "כוּלָּן", "חוֹלִין."]) ∧
    (haggaiReading true false = true ∧ haggaiReading s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 77).take 6 = ["בְּשֶׁהָיוּ", "שָׁם", "כְּשֵׁירִים", "וּשְׁחָטוֹ", "לְשֵׁם", "פְּסוּלִין."]) ∧
    (finalReading true q = true ∧ haggaiReading true true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.SlaughteredForThoseWhoCannotEat
