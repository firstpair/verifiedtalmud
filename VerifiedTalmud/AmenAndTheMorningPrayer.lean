import VerifiedTalmud.Catalog
/-! 4:6:6. In the cases reported in Rabbi Zeira’s name, changing whether one can finish in time for Amen affects the decision to start precisely when the morning prayer is still outstanding. Switching between the two day-specific responses changes the test precisely when the morning prayer is outstanding and the two possible deadlines give different answers. -/
namespace Talmud.AmenAndTheMorningPrayer
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "זְעוֹרָא", "נִתְפַּלֵּל", "שֶׁל", "שַׁחֲרִית", "וּבָא", "וּמְצָאָן", "מִתְפַּלְלִין", "שֶׁל", "מוּסָף", "מִתְפַּלֵּל", "עִמָּהֶן.", "לֹא", "נִתְפַּלֵּל", "שֶׁל", "שַׁחֲרִית", "וּבָא", "וּמְצָאָן", "מִתְפַּלְלִין", "שֶׁל", "מוּסָף.", "אִם", "יוֹדֵעַ", "הוּא", "שֶׁהוּא", "מַתְחִיל", "וְגוֹמֵר", "עַד", "שֶׁלֹּא", "יַתְחִיל", "שְׁלִיחַ", "צִיבּוּר", "כְּדֵי", "לַעֲנוֹת", "אַחֲרָיו", "אָמֵן", "יִתְפַּלֵּל", "וְאִם", "לָאו", "אַל", "יִתְפַּלֵּל.", "בְּאֵי", "זֶה", "אָמֵן", "אָמְרוּ.", "תְּרֵין", "אֲמוֹרָאִין", "חַד", "אָמַר", "בְּאָמֵן", "שֶׁל", "הָאֵל", "הַקָּדוֹשׁ.", "וְחָרָנָה", "אָמַר", "בְּאָמֵן", "שֶׁל", "שׁוֹמֵעַ", "תְּפִילָּה.", "אָמַר", "רִבִּי", "פִּינְחָס", "וְלֹא", "פְלִיגִון.", "מַאן", "דָּמַר", "בְּאָמֵן", "שֶׁל", "הָאֵל", "הַקָּדוֹשׁ", "בְּשַׁבָּת.", "וּמַאן", "דָּמַר", "בְּאָמֵן", "שֶׁל", "שׁוֹמֵעַ", "תְּפִילָּה", "בְּחוֹל."]

def ready (already canFinish : Bool) := already || canFinish
def target (sabbath holy hears : Bool) := if sabbath then holy else hears

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 2 = ["רִבִּי", "זְעוֹרָא"]) else
  if p = «rabbi-pinchas» then decide ((words.drop 65).take 2 = ["רִבִּי", "פִּינְחָס"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 7).take 10 = ["נִתְפַּלֵּל", "שֶׁל", "שַׁחֲרִית", "וּבָא", "וּמְצָאָן", "מִתְפַּלְלִין", "שֶׁל", "מוּסָף", "מִתְפַּלֵּל", "עִמָּהֶן."] ∧
     (words.drop 37).take 9 = ["כְּדֵי", "לַעֲנוֹת", "אַחֲרָיו", "אָמֵן", "יִתְפַּלֵּל", "וְאִם", "לָאו", "אַל", "יִתְפַּלֵּל."]) ∧
    (ready a true ≠ ready a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a h s : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 64).take 5 = ["אָמַר", "רִבִּי", "פִּינְחָס", "וְלֹא", "פְלִיגִון."] ∧
     (words.drop 71).take 5 = ["בְּאָמֵן", "שֶׁל", "הָאֵל", "הַקָּדוֹשׁ", "בְּשַׁבָּת."] ∧
     (words.drop 78).take 5 = ["בְּאָמֵן", "שֶׁל", "שׁוֹמֵעַ", "תְּפִילָּה", "בְּחוֹל."]) ∧
    (ready a (target true h s) ≠ ready a (target false h s) ↔ a = false ∧ h ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> cases s <;> decide

end Talmud.AmenAndTheMorningPrayer
