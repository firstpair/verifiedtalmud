import VerifiedTalmud.Catalog
/-! 16:3:3. Keep the correction of the referent distinct from the three reported explanations. -/
namespace Talmud.AbijahReferentAndExplanations
open Catalog

def words : List String := ["כְּתִיב.", "וַיַכּוּ", "בָהֶם", "אֲבִיָּה", "וְעַמּוֹ", "מַכָּה", "גְדוֹלָה", "מְאֹד.", "אָמַר", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא.", "שֶּׁהֶעֱבִיר", "הַכָּרַת", "פְּנֵיהֶם", "שֶׁל", "יִשְׂרָאֵל.", "הָדָא", "הִיא", "דִכְתִיב", "הַכָּרַת", "פְּנֵיהֶם", "עָנְתָה", "בָם", "וגו׳.", "זֶה", "הַחוֹטֶם.", "רִבִּי", "אִמִּי", "אָמַר.", "שֶׁהוֹשִׁיב", "עֲלֵיהֶם", "מִשְׁמָרוֹת", "שְׁלֹשָׁה", "יָמִים", "עַד", "שֶׁנִּתְקַלְקֵל", "צוּרָתָן.", "הָדָא", "הִיא", "דִכְתִיב", "עָצְמוּ", "לִי", "אַלְמְנוֹתָיִךְ", "מֵחוֹל", "יַמִּים.", "וְתַנֵּי", "כֵן", "אֵין", "מְעִידִין", "אֶלָּא", "עַל", "פַּרְצוּף", "פָּנִים", "עִם", "הַחוֹטֶם.", "כְּתִיב", "וְלֹא", "עָצַר", "כֹּחַ", "יָרָבְעַם", "עוֹד", "בִּימֵי", "אֲבִיָּה", "[וַיִגְּפֵהוּ]", "יי", "וַיָּמוֹת.", "אָמַר", "רִבִּי", "שְׁמוּאֵל.", "אַתְ", "סָבוּר", "שֶׁהוּא", "יָרָבְעַם.", "אֵינָהּ", "אֶלָּא", "אֲבִיָּה.", "וְלָמָּה", "נִיגַּף.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "עַל", "שֶׁחִישֵּׂד", "אֶת", "יָרָבְעַם", "בְּרַבִּים.", "הָדָא", "הִיא", "דִכְתִיב", "וְאַתֶּם", "הֲמוֹן", "רָב", "וְעִמָּכֶם", "עֶגְלֵי", "הַזָּהָב", "אֲשֶּׁר", "עָשָׂה", "לָכֶם", "יָרָבְעַם", "לֵאלֹהִים.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "עַל", "שֶׁבִּיזֶּה", "אֶת", "אֲחִיָּה", "הַשִּׁילוֹנִי", "רַבֵּיהּ.", "וְדָה", "הִיא", "דִכְתִיב", "וַיִּקָּבְצוּ", "אֵלָיו", "אֲנָשִׁים", "בְּנֵי", "בְלִיַּעַל", "עַל", "דְּצַוָוח", "לַאֲחִיָּה", "הַשִּׁילוֹנִי", "[בְּלִיַּעַל].", "וְרַבָּנִין", "אָמְרִין.", "עַל", "יְדֵי", "שֶׁבָּאת", "עֲבוֹדָה", "זָרָה", "לְיָדוֹ", "וְלֹא", "בִיעֲרָהּ.", "הָדָא", "הִיא", "דִכְתִיב", "וַיִּרְדּוֹף", "אֲבִיָּה", "אֲחַרֵי", "יָרָבְעַם", "וַיִּלְכֹּד", "מִמֶּנּוּ", "עָרִים", "אֶת", "בֵּיתְאֵל", "וְאֶת", "בְּנוֹתֶיהָ.", "וּכְתִיב", "וַיָּשֶׂם", "אֶת", "הָאֶחָד", "בְבֵיתאֵל", "וְאֶת", "הָאֶחָד", "נָתַן", "בְּדָן."]

def referent (p : Person) := p = «abijah-of-judah»
inductive Reason where | publicCharge | slight | neglected deriving DecidableEq
def account (p : Person) : Option Reason :=
  if p = «rabbi-yochanan-b-napacha» then some .publicCharge else if p = «rabbi-shimon-b-lakish» then some .slight else none

def inPassage (p : Person) : Bool :=
  if p = «abijah-of-judah» then decide ((words.drop 3).take 1 = ["אֲבִיָּה"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 61).take 1 = ["יָרָבְעַם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 80).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 102).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «ahijah-the-shilonite» then decide ((words.drop 110).take 2 = ["אֲחִיָּה", "הַשִּׁילוֹנִי"]) else
  false

theorem referentCorrection  :
    (inPassage «abijah-of-judah» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 71).take 7 = ["אַתְ", "סָבוּר", "שֶׁהוּא", "יָרָבְעַם.", "אֵינָהּ", "אֶלָּא", "אֲבִיָּה."]) ∧
    (referent «abijah-of-judah» ∧ ¬ referent «yerovam-(son-of-nebat)») := by
  refine ⟨by decide, ?_⟩
  unfold referent
  decide

theorem reports  :
    (inPassage «abijah-of-judah» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     (words.drop 83).take 5 = ["עַל", "שֶׁחִישֵּׂד", "אֶת", "יָרָבְעַם", "בְּרַבִּים."] ∧
     (words.drop 107).take 6 = ["עַל", "שֶׁבִּיזֶּה", "אֶת", "אֲחִיָּה", "הַשִּׁילוֹנִי", "רַבֵּיהּ."] ∧
     (words.drop 128).take 8 = ["עַל", "יְדֵי", "שֶׁבָּאת", "עֲבוֹדָה", "זָרָה", "לְיָדוֹ", "וְלֹא", "בִיעֲרָהּ."]) ∧
    (account «rabbi-yochanan-b-napacha» = some .publicCharge ∧ account «rabbi-shimon-b-lakish» = some .slight ∧ account «rabbi-yochanan-b-napacha» ≠ account «rabbi-shimon-b-lakish» ∧ account «rabbi-yochanan-b-napacha» ≠ some .neglected ∧ account «rabbi-shimon-b-lakish» ≠ some .neglected) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbijahReferentAndExplanations
