import VerifiedTalmud.Catalog
/-! 1:9:2–3. The second flag follows Rabbi Yuda, taken as Rabbi Yehuda bar Ilai, who has them bring and recite. The second flag adopts the report of Rabbi Ba and Rabbi Ḥiyya. -/
namespace Talmud.TenantsOfAncestralEstates
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּנֵּי", "חָכוֹרֵי", "בָּתֵּי", "אָבוֹת", "אֵינָן", "מְבִיאִין.", "רִבִּי", "יוּדָה", "אוֹמֵר", "הֵן", "עַצְמָן", "מְבִיאִין", "וְקוֹרִין."]
def paragraph3 : List String := ["רִבִּי", "זְעִירָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בֶּחָכוֹרֵי", "בָּתֵּי", "אָבוֹת", "הִיא", "מַתְנִיתָה.", "רִבִּי", "הִילָא", "רִבִּי", "יָסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בְּבַעֲלֵי", "אֲרִיסִיּוּת", "וְחָכוֹרוֹת", "הִיא", "מַתְנִיתָה.", "הֲווֹן", "בָּעֵיי", "מֵימַר", "מָאן", "דְּאָמַר", "בְּבַעֲלֵי", "אֲרִיסִיּוּת", "וְחָכוֹרוֹת", "הִיא", "מַתְנִיתָה.", "הָא", "בְּאָרִיס", "וֶחָכוֹר", "לֹא.", "בְּאָרִיס", "לְשָׁעָה", "וְחָכוֹר", "לְשָׁעָה.", "הָא", "בְּאָרִיס", "לְעוֹלָם", "וְבְחָכוֹר", "לְעוֹלָם", "מֵבִיא.", "אָתָא", "רִבִּי", "בָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אֲפִילוּ", "בְּאָרִיס", "לְעוֹלָם", "וְבְחָכוֹר", "לְעוֹלָם", "אֵינוֹ", "מֵבִיא.", "לָמָּה.", "בְּבַעֲלֵי", "אֲרִיסִיּוּת", "וְחָכוֹרוֹת", "הִיא", "מַתְנִיתָא."]

def words : List String := paragraph2 ++ paragraph3
abbrev brings (ancestralTenant yudaView : Bool) := !ancestralTenant || yudaView
abbrev tenantBrings (permanent finalReport : Bool) := permanent && !finalReport

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 3 = ["רִבִּי", "יוֹחָנָן", "בְּבַעֲלֵי"]) else
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 26).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 2).take 5 = ["חָכוֹרֵי", "בָּתֵּי", "אָבוֹת", "אֵינָן", "מְבִיאִין."]) ∧
    (brings true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 70).take 7 = ["אֲפִילוּ", "בְּאָרִיס", "לְעוֹלָם", "וְבְחָכוֹר", "לְעוֹלָם", "אֵינוֹ", "מֵבִיא."]) ∧
    (tenantBrings p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TenantsOfAncestralEstates
