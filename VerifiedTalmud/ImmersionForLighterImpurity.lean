import VerifiedTalmud.Catalog
/-! 3:6:3–4. The flags mark a lighter impurity, a severe one too, and Rabbi Yuda’s view. For him the lighter impurity has no standing beside the severe one. The same flags. The Sages require immersion; Rabbi Yuda exempts her even when the severe impurity came last. -/
namespace Talmud.ImmersionForLighterImpurity
open Catalog

def paragraph3 : List String := ["מַה", "טַעַם", "דְּרִבִּי", "יוּדָה", "מִשֻּׁם", "מַה", "מוֹעִיל", "הוּא", "שֶׁהוּא", "טוֹבֵל", "שֶׁאִם", "שֵׁם", "לְטוּמְאָה", "קַלָּה", "אֵצֶל", "טוּמְאָה", "חֲמוּרָה.", "מַה", "נָפַק", "מִבֵּינֵיהוֹן", "רָאָה", "קֶרִי", "אִין", "תֵּימַר", "מַה", "מוֹעִיל", "שֶׁהוּא", "טוֹבֵל", "מוֹעִיל", "הוּא", "הֲוֵי", "לֵית", "טַעֲמֵיהּ", "דְּלָא", "מִשּׁוּם", "שֶׁאֵין", "שֵׁם", "לְטוּמְאָה", "קַלָּה", "אֵצֶל", "טוּמְאָה", "חֲמוּרָה."]
def paragraph4 : List String := ["עַד", "כְּדוֹן", "כְּשֶׁבָּאָת", "לוֹ", "טוּמְאָה", "קַלָּה", "בְּסוֹף.", "אֲפִילוּ", "בָּאָת", "לוֹ", "טוּמְאָה", "חֲמוּרָה", "בְסוֹף.", "נִשְׁמְעִינָהּ", "מִן", "הֲדָא", "וְהַמְּשַׁמֶּשֶׁת", "שֶׁרָאֲתָה", "נִדָּה", "צְרִיכָה", "טְבִילָה", "וְרִבִּי", "יוּדָה", "פּוֹטֵר.", "הֲדָא", "אָמְרָה", "הִיא", "הֲדָא", "הִיא", "אֲדָא."]

def words : List String := paragraph3 ++ paragraph4
abbrev needsImmersion (lighter severeAlso yudaView : Bool) := lighter && !(severeAlso && yudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 63).take 3 = ["וְרִבִּי", "יוּדָה", "פּוֹטֵר."]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 6 = ["שֶׁאֵין", "שֵׁם", "לְטוּמְאָה", "קַלָּה", "אֵצֶל", "טוּמְאָה"]) ∧
    (needsImmersion true true true = false ∧ needsImmersion true false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 61).take 5 = ["צְרִיכָה", "טְבִילָה", "וְרִבִּי", "יוּדָה", "פּוֹטֵר."]) ∧
    (needsImmersion true true false = true ∧ needsImmersion true true true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ImmersionForLighterImpurity
