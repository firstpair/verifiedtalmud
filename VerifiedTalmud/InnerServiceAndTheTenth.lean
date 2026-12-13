import VerifiedTalmud.Catalog
/-! 1:1:11. Rabbi Yose bar Ḥanina asks about the tenth of an ephah. The argument from what Moses taught Aaron rules out offering it whole only if the whole offering would require instruction at that encounter. If the outside service had been taught already, silence about it at the meeting inside is compatible with either proposal. -/
namespace Talmud.InnerServiceAndTheTenth
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה", "בָעֵי.", "עֲשִׂירִית", "הָאֵיפָה", "הֵיאַךְ", "קְרֵבָה.", "(חֶצְיָים)", "[חֶצְיָיהּ]", "קְרֵיבָה", "אוֹ", "שְׁלֵימָה", "קְרֵבָה.", "מִן", "מַה", "דִכְתִיב", "וַיָּבֹא", "מֹשֶׁה", "וְאַהֲרֹן", "אֶל", "אֹהֶל", "מוֹעֵד.", "[מְלַמֵּד]", "שֶׁלֹּא", "בָא", "עִמּוֹ", "אֶלָּא", "לְלַמְּדוֹ", "עַל", "מַעֲשֵׂה", "הַקְּטֹרֶת.", "הָדָא", "אָמְרָה.", "חֶצְיָים", "קְרֵבָה.", "אִין", "תֵּימַר.", "שְׁלֵימָה", "קְרֵבָה.", "נִיתְנֵי.", "עַל", "מַעֲשֵׂה", "קְטוֹרֶת", "וְעַל", "עֲשִׂירִית", "הָאֵיפָה.", "אָמַר", "רִבִּי", "תַנְחוּם", "בַּר", "יוּדָן.", "וְלֹא", "בָעֲבוֹדוֹת", "שֶׁבִּפְנִים", "אֲנָן", "קַיָימִין.", "כְּבָר", "לִימְּדוֹ", "עֲבוֹדוֹת", "שֶׁבַּחוּץ."]

def predicts (whole outsideAlreadyTaught : Bool) := whole && !outsideAlreadyTaught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה"]) else
  if p = «moses» then decide ((words.drop 19).take 1 = ["מֹשֶׁה"]) else
  if p = «aaron» then decide ((words.drop 20).take 1 = ["וְאַהֲרֹן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 39).take 9 = ["שְׁלֵימָה", "קְרֵבָה.", "נִיתְנֵי.", "עַל", "מַעֲשֵׂה", "קְטוֹרֶת", "וְעַל", "עֲשִׂירִית", "הָאֵיפָה."] ∧
     (words.drop 18).take 6 = ["וַיָּבֹא", "מֹשֶׁה", "וְאַהֲרֹן", "אֶל", "אֹהֶל", "מוֹעֵד."]) ∧
    (predicts w false = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 53).take 9 = ["וְלֹא", "בָעֲבוֹדוֹת", "שֶׁבִּפְנִים", "אֲנָן", "קַיָימִין.", "כְּבָר", "לִימְּדוֹ", "עֲבוֹדוֹת", "שֶׁבַּחוּץ."]) ∧
    (predicts w true = false ∧ predicts w true = predicts (!w) true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.InnerServiceAndTheTenth
