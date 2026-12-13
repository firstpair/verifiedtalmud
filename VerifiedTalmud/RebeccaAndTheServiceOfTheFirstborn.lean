import VerifiedTalmud.Catalog
/-! 1:11:2. Keep the biblical garment argument distinct from the two speakers in the introductory account. The dates in that introduction are measured in half years. -/
namespace Talmud.RebeccaAndTheServiceOfTheFirstborn
open Catalog

def words : List String := ["הלכה:", "[אֵין", "בֵּין", "בָּמָה", "גְּדוֹלָה", "לְבָמָה", "קְטַנָּה", "כו׳].", "רִבִּי", "יֹוחָנָן", "עֲבַד", "תְּלַת", "שְׁנִין", "וּפְלַג", "דְּלָא", "נְחַת", "לְבֵית", "וַועֲדָא", "מִן", "צַעֲרָא.", "בְּסוֹפָא", "חֲמַא", "רִבִּי", "אֶלְעָזָר", "בַּחֶילְמֵיהּ.", "לְמָחָר", "סִינַי", "נְחַת", "וּמְחַדֵּת", "לְכוֹן", "מִילָּה.", "עָאַל", "וְאָמַר", "קוֹמֵיהוֹן.", "מֵאֵיכָן", "קָשַׁט", "הַקּוֹשֵׁט", "הַזֶּה", "שֶׁתְּהֵא", "עֲבוֹדָה", "בִּבְכוֹרוֹת.", "מִן", "הַדֵין", "קִרְיָיה.", "כִּי", "לִי", "כָּל", "בְּכוֹר", "בְּיוֹם", "הַכּוֹתִי", "כָל", "בְּכוֹר", "בְּאֶרֶץ", "מִצְרַיִם", "וגו׳.", "וְכָתוּב", "וּבְכָל", "אֱלֹהֵי", "מִצְרַיִם", "אֶעֱשֶׂה", "שְׁפָטִים", "וגו׳.", "קוֹדֶם", "לָכֵן", "מֶה", "הָיוּ", "עוֹשִׂין.", "וַתִּקַּח", "רִבְקָה", "אֶת", "בִּגְדֵי", "עֵשָׂו", "בְּנָהּ", "הַגָּדֹל", "הַחֲמוּדוֹת", "אֲשֶׁר", "אִתָּהּ", "בַּבָּיִת.", "מָהוּ", "הַחֲמוּדוֹת.", "שֶׁהָיָה", "מְשַׁמֵּשׁ", "בִּכְהוּנָּה", "גְדוֹלָה.", "אָמַר", "רִבִּי", "לֵוִי.", "שָׁבַר", "יי", "מַטֵּה", "רְשָׁעִים.", "אֵילּוּ", "הַבְּכוֹרוֹת", "שֶׁהִקְרִיבוּ", "לָעֶגֶל", "תְּחִילָּה."]

def garment (taker son : Person) := taker = «rebecca» ∧ son = «esau»
def dream (absent observer : Person) := absent = «rabbi-yochanan-b-napacha» ∧ observer = «rabbi-elazar-b-pedat»

def inPassage (p : Person) : Bool :=
  if p = «rebecca» then decide ((words.drop 68).take 1 = ["רִבְקָה"]) else
  if p = «esau» then decide ((words.drop 71).take 1 = ["עֵשָׂו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רִבִּי", "יֹוחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  if p = «rabbi-levi» then decide ((words.drop 85).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem textualCase (a b c d : Person) :
    (inPassage «rebecca» = true ∧
     inPassage «esau» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 5 = ["בְּסוֹפָא", "חֲמַא", "רִבִּי", "אֶלְעָזָר", "בַּחֶילְמֵיהּ."] ∧
     (words.drop 67).take 7 = ["וַתִּקַּח", "רִבְקָה", "אֶת", "בִּגְדֵי", "עֵשָׂו", "בְּנָהּ", "הַגָּדֹל"] ∧
     (words.drop 80).take 4 = ["שֶׁהָיָה", "מְשַׁמֵּשׁ", "בִּכְהוּנָּה", "גְדוֹלָה."]) ∧
    (garment a b → dream c d → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a ≠ b ∧ c ≠ d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  decide

theorem consequence (start finish : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 9 = ["תְּלַת", "שְׁנִין", "וּפְלַג", "דְּלָא", "נְחַת", "לְבֵית", "וַועֲדָא", "מִן", "צַעֲרָא."]) ∧
    (finish = start + (3*2+1) → ∀ years extra : Nat, extra < 2 → (finish = start + 2*years + extra ↔ years = 3 ∧ extra = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RebeccaAndTheServiceOfTheFirstborn
