import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:4:2–4. The first flag marks produce called holy, the second that its tithes were separated. Untithed produce (ṭevel) counts as holy for the removal, so it must be dealt with; tithed produce does not. The letter adds thirty days to the year. A lunar year of 354 days, assumed here, becomes 384. Rabban Gamliel with the elders on the Temple Mount is taken to be Rabban Gamliel the Elder, and the scribe Yoḥanan the Cohen to be Yoḥanan the scribe of the parallel accounts; Rebbi Jehudah is the Tanna. -/
namespace Talmud.ThirtyDaysAddedByLetter
open Catalog

def paragraph2 : List String := ["הלכה:", "וְלֹא", "טֵבֵל", "הוּא.", "רִבִּי", "הִילָא", "בְשֵׁם", "שְׁמוּאֵל", "זֹאת", "אוֹמֶרֶת", "שֶׁהַטֵּבֵל", "קָרוּי", "קוֹדֶשׁ."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "יוּדָה", "מַעֲשֶׂה", "בְּרַבָּן", "גַּמְלִיאֶל", "וְהַזְּקֵנִים", "שֶׁהָיוּ", "יוֹשְׁבִין", "עַל", "מַעֲלוֹת", "הָאוּלָם", "בְּהַר", "הַבָּיִת.", "וְהָיָה", "יוֹחָנָן", "הַכֹּהֵן", "הַסּוֹפֵר", "הַלָּז", "יוֹשֵׁב", "לִפְנֵיהֶן.", "אָמְרוּ", "לוֹ", "צֵא", "וּכְתוֹב."]
def paragraph4 : List String := ["אַחֵינוּ", "בְּנֵי", "גָלִילָא", "עִילָּאָה", "בְּנֵי", "גָלִילָא", "אַרְעִיתָא", "שְׁלָמְכוֹן", "יִסְגֵּא.", "מוֹדַעְנָא", "לְכוֹן", "דְּמָטָא", "זְמַן", "בִּיעוּרָא", "תַּפְקוּן", "מַעְשְׂרַיָּא", "מִן", "מַעֲטָנֵי", "זֵיתָא.", "לְאַחָנָא", "בְּנֵי", "דְרוֹמָא", "עִילָּאָה", "וּבְנֵי", "דְרוֹמָא", "אַרְעִיתָא", "מוֹדַעְנָא", "לְכוֹן", "דְּמָטָא", "זְמַן", "בִּיעוּרָא", "תַּפְקוּן", "מַעְשְׂרַיָּא", "מֵעֳמְרֵי", "שִׁיבֳּלַיָּא.", "לְאַחָנָא", "בְּנֵי", "גָלוּתָא", "דְבָבֶל", "וּבְנֵי", "גָלוּתָא", "דְמָדַי", "וּבְנֵי", "גָלוּתָא", "דְיָוָון", "וּשְׁאָר", "כָּל", "גַּלְוָותְהוֹן", "דְּיִשְׂרָאֵל", "שְׁלָמְכוֹן", "יִסְגֵּא.", "מוֹדַע", "אֲנָא", "לְכוֹן", "דְּאִימְרַיָּא", "רְכִיכִין", "וְגוֹזָלַיָיא", "דְּקִיקִין", "וּשְׁפַר", "בְאַנְפַּיי", "וּבְאַנְפֵּי", "חֲבֵרַיי", "מוֹסְפָא", "עַל", "שַׁתָּא", "זֶה", "תַּלְתִּין", "יוֹמִין."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustRemove (calledHoly tithed : Bool) := calledHoly && !tithed
abbrev yearLength (lunar added : Nat) : Nat := lunar + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 4).take 4 = ["רִבִּי", "הִילָא", "בְשֵׁם", "שְׁמוּאֵל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["בְשֵׁם", "שְׁמוּאֵל", "זֹאת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["אָמַר", "רִבִּי", "יוּדָה", "מַעֲשֶׂה"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 17).take 3 = ["בְּרַבָּן", "גַּמְלִיאֶל", "וְהַזְּקֵנִים"]) else
  if p = «yohanan-the-scribe» then decide ((words.drop 28).take 3 = ["יוֹחָנָן", "הַכֹּהֵן", "הַסּוֹפֵר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «yohanan-the-scribe» = true ∧
     (words.drop 8).take 5 = ["זֹאת", "אוֹמֶרֶת", "שֶׁהַטֵּבֵל", "קָרוּי", "קוֹדֶשׁ."]) ∧
    (mustRemove true false = true ∧ mustRemove h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «yohanan-the-scribe» = true ∧
     (words.drop 100).take 6 = ["מוֹסְפָא", "עַל", "שַׁתָּא", "זֶה", "תַּלְתִּין", "יוֹמִין."]) ∧
    (yearLength 354 30 = 384) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyDaysAddedByLetter
