import VerifiedTalmud.Catalog
/-! 7:1:17–19. The reason given is that a strap may break and delay the commandment. Within the limit it is brought to the burial ground. Rabbi Zeira’s saying stands between the two rules. -/
namespace Talmud.PallbearersAndTheAbandonedDead
open Catalog

def paragraph17 : List String := ["תַּנִּי", "הַכַּתָּפִים", "אֲסוּרִים", "בִּנְעִילַת", "הַסַּנְדָּל", "שֶׁמָּא", "יִפְסֹק", "סַנְדָּלוֹ", "שֶׁלְּאֶחָד", "מֵהֶן", "וְנִמְצָא", "מִתְעַכֵּב", "מִן", "הַמִּצְוֹת."]
def paragraph18 : List String := ["רִבִּי", "זְעִירָא", "שְׁמַע", "בְּדִיבּוּרֵיהּ.", "אָתוּן", "בָעֵיי", "מִיזְקְפוּנֵיהּ", "וְאַשְׁכְּחוּנֵיהּ", "אִיעָנֵי.", "אָמְרוּ", "לֵיהּ.", "מַהוּ", "אָכֵן.", "אָמַר", "לוֹן.", "לָהֶן", "דְּתַנִּינָן", "וְהַחַי", "יִתֵּן", "אֶל", "לִבּוֹ."]
def paragraph19 : List String := ["הַמּוֹצֵא", "מֵת", "מִצְוָה", "הֲרֵי", "זֶה", "מִיטַּפֵּל", "בּוֹ", "וְקוֹבְרוֹ", "בִּמְקוֹמוֹ.", "אֵימָתַי.", "בִּזְמַן", "שֶּׁמְּצָאוֹ", "חוּץ", "לִתְחוּם.", "אֲבָל", "אִם", "מְצָאוֹ", "בְּתוֹךְ", "הַתְּחוּם", "הֲרֵי", "זֶה", "מֵבִיאוֹ", "בִּמְקוֹם", "הַקְּבָרוֹת", "וְקוֹבְרוֹ."]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev mayWearSandals (pallbearer : Bool) := !pallbearer
abbrev buryWhereFound (outsideLimit : Bool) := outsideLimit

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 4 = ["הַכַּתָּפִים", "אֲסוּרִים", "בִּנְעִילַת", "הַסַּנְדָּל"]) ∧
    (mayWearSandals p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 45).take 4 = ["בִּזְמַן", "שֶּׁמְּצָאוֹ", "חוּץ", "לִתְחוּם."]) ∧
    (buryWhereFound o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PallbearersAndTheAbandonedDead
