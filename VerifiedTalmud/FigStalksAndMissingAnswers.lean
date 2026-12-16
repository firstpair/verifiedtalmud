import VerifiedTalmud.Catalog
/-! 5:2:1–2. Ben Zakkai asks about fig stalks. Absent contradiction, ignorance invalidates testimony only on a primary investigation. The gloss illustrates the detail with plucking by the stalks. A contradiction invalidates either category regardless of gaps elsewhere. -/
namespace Talmud.FigStalksAndMissingAnswers
open Catalog

def paragraph1 : List String := ["משנה:", "כָּל", "הַמַּרְבֶּה", "בִבְדִּיקוֹת", "הֲרֵי", "זֶה", "מְשׁוּבָּח.", "מַעֲשֶׂה", "וּבָדַק", "בֶּן", "זַכַּאי", "בְּעוּקְצֵי", "תְאֵנִים.", "וּמַה", "בֵּין", "חֲקִירוֹת", "לִבְדִיקוֹת.", "אֶלָּא", "שֶׁבַּחֲקִירוֹת", "אֶחָד", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "עֵדוּתָן", "בְּטֵילָה.", "בְּדִיקוֹת", "אָמַר", "אֶחָד", "אֵינִי", "יוֹדֵעַ", "וַאֲפִלּוּ", "שְׁנַיִם", "אוֹמְרִים", "אֵין", "אָנוּ", "יוֹדְעִין", "עֵדוּתָן", "קַיֶימֶת.", "אֶחָד", "חֲקִירוֹת", "וְאֶחָד", "בְּדִיקוֹת", "בִּזְמַן", "שֶׁהֵן", "מַכְחִישִׁין", "זֶה", "אֶת", "זֶה", "עֵדוּתָן", "בְּטֵילָה:"]
def paragraph2 : List String := ["הלכה:", "כָּל", "הַמַּרְבֶּה", "בִבְדִּיקוֹת", "כול׳.", "בַּמֶּה", "לִקְטָן.", "בְּעוּקְצֵיהֶן", "לִקְטָן.", "בַּמֶּה", "אֲכָלָן.", "בְּגַלְעִינֵיהֶן."]

def words : List String := paragraph1 ++ paragraph2
abbrev survives416 (primary unknown conflict : Bool) := !conflict && !(primary && unknown)

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 9).take 2 = ["בֶּן", "זַכַּאי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 7).take 6 = ["מַעֲשֶׂה", "וּבָדַק", "בֶּן", "זַכַּאי", "בְּעוּקְצֵי", "תְאֵנִים."] ∧
     (words.drop 17).take 8 = ["אֶלָּא", "שֶׁבַּחֲקִירוֹת", "אֶחָד", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "עֵדוּתָן", "בְּטֵילָה."]) ∧
    (survives416 true u false ≠ survives416 false u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p u : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 42).take 8 = ["בִּזְמַן", "שֶׁהֵן", "מַכְחִישִׁין", "זֶה", "אֶת", "זֶה", "עֵדוּתָן", "בְּטֵילָה:"] ∧
     (words.drop 55).take 4 = ["בַּמֶּה", "לִקְטָן.", "בְּעוּקְצֵיהֶן", "לִקְטָן."]) ∧
    (survives416 p u true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases u <;> decide

end Talmud.FigStalksAndMissingAnswers
