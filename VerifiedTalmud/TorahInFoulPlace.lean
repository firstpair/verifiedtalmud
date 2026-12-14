import VerifiedTalmud.Catalog
/-! 10:1:10–11. The flags mark denial of one verse, one translation and one a fortiori inference. They reasoned that by day they would see what lay before them. At night it is forbidden. -/
namespace Talmud.TorahInFoulPlace
open Catalog

def paragraph10 : List String := ["כְּתִיב", "כִּי", "דְבַר", "יְי", "בָּזָה.", "אֵין", "לִי", "אֶלָּא", "בִּזְמַן", "שֶׁבִּיזָּה", "דִבְרֵי", "תוֹרָה.", "מְנַיִין", "אֲפִילוּ", "כָפַר", "בְּמִקְרָא", "אֶחָד", "בְּתַרְגּוּם", "אֶחָד", "בְּקַל", "וָחוֹמֶר", "אֶחָד.", "תַּלְמוּד", "לוֹמַר", "וְאֶת", "מִצְוָותוֹ", "הֵפַר.", "בְּמִקְרָא", "אֶחָד", "וַאֲחוֹת", "לוֹטָן", "תִּמְנָע.", "בְּתַרְגּוּם", "אֶחָד", "וַיִּקְרָא", "לוֹ", "לָבָן", "יְגַר", "שָׂהֲדוּתָא.", "בְּקַל", "וָחוֹמֶר", "אֶחָד", "כִּי", "שִׁבְעָתַיִם", "יֻקַּם", "קָיִן", "וגו׳."]
def paragraph11 : List String := ["דָּבָר", "אַחֵר.", "כִּי", "דְבַר", "יְי", "בָּזָה.", "זֶה", "שֶׁהוּא", "מַזְכִּיר", "דִּבְרֵי", "תוֹרָה", "בְמָקוֹם", "מְטוּנָּף.", "כְּהָדָא", "רִבִּי", "אִילָא", "וַחֲבֵרַיָיא", "הֲווֹן", "יְתִיבִין", "קוֹמֵי", "פּוֹנְדָּקִיָּה", "בְרַמְשָׁא.", "אָמְרִין.", "מָהוּ", "מֵימַר", "מִילָּא", "דְאוֹרִיָיא.", "אָמְרִין.", "מִכֵּיוָן", "דְּאִילּוּ", "הֲוָה", "אָיְמָמָא", "הֲוִינָן", "חֲמֵיי", "מַה", "קוֹמֵינָן.", "בְּרַם", "כְּדוֹן", "אֲסִיר."]

def words : List String := paragraph10 ++ paragraph11
abbrev denies (verse targum inference : Bool) := verse || targum || inference
abbrev asked (p : Person) : Bool := decide (p = «rabbi-ila-jerusalem»)
abbrev allowed (daylight : Bool) := daylight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 62).take 1 = ["אִילָא"]) else
  false

theorem textualCase (v t i : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 13).take 9 = ["אֲפִילוּ", "כָפַר", "בְּמִקְרָא", "אֶחָד", "בְּתַרְגּוּם", "אֶחָד", "בְּקַל", "וָחוֹמֶר", "אֶחָד."]) ∧
    (denies v t i = false ↔ v = false ∧ t = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases t <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 61).take 3 = ["רִבִּי", "אִילָא", "וַחֲבֵרַיָיא"] ∧
     (words.drop 83).take 3 = ["בְּרַם", "כְּדוֹן", "אֲסִיר."]) ∧
    (asked «rabbi-ila-jerusalem» = true ∧ allowed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahInFoulPlace
