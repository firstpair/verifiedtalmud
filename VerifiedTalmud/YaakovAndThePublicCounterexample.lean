import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:3:9. Rabbi Yaakov bar Aḥa limits a quoted claim to a case not publicly known. In a logical model of those reports, the restriction matters only beyond thirty days. This is an analysis of the narrative, not a claim about survival. A reported case satisfying the visibility condition can never refute the qualified statement. Refuting it would require both a longer interval and the absence of that very condition. -/
namespace Talmud.YaakovAndThePublicCounterexample
open Catalog

def words : List String := ["שָּׁאֲלוּ", "אֶת", "רִבִּי", "אֱלִיעֶזֶר.", "דּוֹר", "אַחַד", "עָשָׂר", "שֶׁבְּמַמְזֵר", "מַהוּ.", "אָמַר", "לָהֶן.", "הָבִיאוּ", "לִי", "דוֹר", "שְׁלִישִׁי", "וַאֲנִי", "מְטָהֲרוֹ.", "וּמַה", "טַעֲמָא", "דְּרִבִּי", "אֱלִיעֶזֶר.", "דְּלָא", "הֲוָה", "אַתְיָיא", "דְרִבִּי", "לִיעֶזֶר", "כְּרִבִּי", "חֲנִינָה.", "דְּאָמַר", "רִבִּי", "חֲנִינָה.", "אַחַת", "לְשִׁשִּׁים", "וּלְשִׁבְעִים", "שָׁנָה", "הַקָּדוֹשּׁ", "בָּרוּךְ", "הוּא", "מֵבִיא", "דֶבֶר", "בָּעוֹלָם", "וּמְכַלֵּה", "מַמְזֵירֵיהֶן", "וְנוֹטֵל", "אֶת", "הַכְּשֵׁירִין", "עִמָּהֶן", "שֶׁלֹּא", "לְפַרְסֵם", "אֶת", "חַטָּאֵיהֶן.", "וְאַיְיתִינָהּ", "כַּיי", "דָמַר", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "בִּמְקוֹם", "אֲשֶׁר", "תִּשָּׁחֵט", "הָעוֹלָה", "תִּשָּׁחֵט", "הַחַטָּאת", "לִפְנֵי", "יי.", "שֶׁלֹּא", "לְפַרְסֵם", "אֶת", "הַחַטָּאִים.", "וּמַה", "טַעַם.", "וְגַם", "הוּא", "חָכָם", "וַיָּבֵא", "רָע.", "לֹא", "מִסְתַּבְּרָא", "דְּלֹא", "אֶלָּא", "זֶהוּ", "וַיָּבֵא", "טוֹב.", "אֶלָּא", "לְלַמְּדָךְ", "שֶׁאֲפִילוּ", "רָעָה", "שֶׁמֵּבִיא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "בָּעוֹלָם", "בְּחָכְמָה", "הוּא", "מֵבִיאָהּ.", "וְאֶת", "דְּבָרָו", "לֹא", "הֵסִיר.", "כָּל", "כָּךְ", "לָמָּה.", "וְקָם", "עַל", "בֵּית", "מְרֵיעִים", "וְעַל", "עֶזְרַת", "פּוֹעֲלֵי", "אָוֶן.", "וְאַתְיָיא", "כְּהַהִיא", "דָמַר", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "בִּמְקוֹם", "אֲשֶׁר", "תִּשָּׁחֵט", "הָעוֹלָה", "תִּשָּׁחֵט", "הַחַטָּאת", "לִפְנֵי", "יי.", "שֶׁלֹּא", "לְפַרְסֵם", "אֶת", "הַחַטָּאִים.", "רַב", "הוּנָא", "אָמַר.", "אֵין", "מַמְזֵר", "חַי", "יוֹתֵר", "מִשְּׁלֹשִׁים", "יוֹם.", "רִבִּי", "זְעִירָא", "כַד", "סְלַק", "לְהָכָא", "שְׁמַע", "קָלִין", "קַרְיָין.", "מַמְזֵירָא", "וּמַמְזֵרְתָה.", "אָמַר", "לוֹן.", "מַהוּ", "כֵן.", "הָא", "אֲזִילָא", "הַהִיא", "דְּרַב", "הוּנָא.", "דְּרַב", "הוּנָא", "אָמַר.", "אֵין", "מַמְזֵר", "חַי", "יוֹתֵר", "מִשְּׁלֹשִׁים", "יוֹם.", "אָמַר", "לֵיהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "עִמָּךְ", "הָיִיתִי", "כַד", "אָמַר", "רִבִּי", "בָּא", "רַב", "הוּנָא", "בְשֵׁם", "רַב.", "אֵין", "מַמְזֵר", "חַי", "יוֹתֵר", "מִשְּׁלֹשִׁים", "יוֹם.", "אֵימָתַי.", "בִּזְמַן", "שֶׁאֵינוֹ", "מְפוּרְסָם.", "הָא", "אִם", "הָיָה", "מְפוּרְסָם", "חַי", "הוּא."]

def fits (known : Bool) (days : Nat) := known = true ∨ days ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 175).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rav-huna» then decide ((words.drop 136).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rav» then decide ((words.drop 187).take 2 = ["בְשֵׁם", "רַב."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["אֶת", "רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 28).take 3 = ["דְּאָמַר", "רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-levi» then decide ((words.drop 51).take 5 = ["וְאַיְיתִינָהּ", "כַּיי", "דָמַר", "רִבִּי", "לֵוִי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 51).take 10 = ["וְאַיְיתִינָהּ", "כַּיי", "דָמַר", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rav-zera» then decide ((words.drop 145).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-abba» then decide ((words.drop 183).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase (d : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-levi» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 139).take 6 = ["אֵין", "מַמְזֵר", "חַי", "יוֹתֵר", "מִשְּׁלֹשִׁים", "יוֹם."] ∧
     (words.drop 196).take 3 = ["בִּזְמַן", "שֶׁאֵינוֹ", "מְפוּרְסָם."] ∧
     (words.drop 199).take 6 = ["הָא", "אִם", "הָיָה", "מְפוּרְסָם", "חַי", "הוּא."]) ∧
    ((fits true d ∧ ¬ fits false d) ↔ 30 < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [fits]

theorem consequence (p : Bool) (d : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-levi» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 150).take 3 = ["שְׁמַע", "קָלִין", "קַרְיָין."] ∧
     (words.drop 159).take 5 = ["הָא", "אֲזִילָא", "הַהִיא", "דְּרַב", "הוּנָא."] ∧
     (words.drop 199).take 6 = ["הָא", "אִם", "הָיָה", "מְפוּרְסָם", "חַי", "הוּא."]) ∧
    (¬ fits p d ↔ p = false ∧ 30 < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> simp [fits]

end Talmud.YaakovAndThePublicCounterexample
