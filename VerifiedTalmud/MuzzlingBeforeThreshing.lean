import VerifiedTalmud.Catalog
/-! 9:1:16–17. A true flag denotes threshing and a false flag treading. The second view extends the rule to treading. The flag marks an ox muzzled outside and then brought in. Rabbi Ezra reads the verse as forbidding threshing with a muzzled ox. -/
namespace Talmud.MuzzlingBeforeThreshing
open Catalog

def paragraph16 : List String := ["בְּדִישׁוֹ", "וְלֹא", "בְדוֹרְכוֹ.", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "אַף", "בְּדוֹרְכוֹ."]
def paragraph17 : List String := ["אָמַר", "רִבִּי", "אָבוּן", "רִבִּי", "עֲקִיבָה", "שָׁאַל", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "מִיבְדְּקוּנֵיהּ.", "חָסַם", "מִבְּחוּץ", "וְהִכְנִיס", "מִבִּפְנִים.", "אָמַר", "לֵיהּ", "בְּבוֹאֲכֶם", "אֶל", "אוֹהֶל", "מוֹעֵד.", "מִבּוֹאֲכֶם", "אֶל", "אוֹהֶל", "מוֹעֵד.", "אָמַר", "רִבִּי", "עֶזְרָא", "לֹא", "תַחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ.", "לֹא", "תָדוּשׁ", "בְּשׁוֹר", "חָסוּם."]

def words : List String := paragraph16 ++ paragraph17
abbrev firstView (threshing : Bool) := threshing
abbrev secondView (_threshing : Bool) := true
abbrev forbidden (muzzledBefore : Bool) := muzzledBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 11).take 2 = ["רִבִּי", "אָבוּן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["עֲקִיבָה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחַי"]) else
  if p = «rabbi-ezra» then decide ((words.drop 36).take 2 = ["רִבִּי", "עֶזְרָא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-ezra» = true ∧
     (words.drop 0).take 3 = ["בְּדִישׁוֹ", "וְלֹא", "בְדוֹרְכוֹ."]) ∧
    (firstView t ≠ secondView t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-ezra» = true ∧
     (words.drop 21).take 4 = ["חָסַם", "מִבְּחוּץ", "וְהִכְנִיס", "מִבִּפְנִים."] ∧
     (words.drop 42).take 4 = ["לֹא", "תָדוּשׁ", "בְּשׁוֹר", "חָסוּם."]) ∧
    (forbidden b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MuzzlingBeforeThreshing
