import VerifiedTalmud.Catalog
/-! 11:2:2. Shmuel’s case uses existing stocks and Reish Lakish’s uses visiting sellers under a differently worded vow. Exactly one route is supplied when only one of the two circumstances holds. The availability of a route in each of the two reported scenarios requires both stocks and visiting sellers. The comparison does not extend one exception to the other vow. -/
namespace Talmud.TwoSourcesForTheFruitPurchase
open Catalog

def words : List String := ["הלכה:", "שְׁמוּאֵל", "אָמַר.", "אָמְרָה", "קוֹנָם", "פֵּירוֹת", "הָעוֹלָם", "עָלַי.", "וְהָיוּ", "שֶׁם", "צְבוּרִים", "בְּסִידָקֵּי.", "יִקַּח", "לָהּ", "מֵהֶן.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "קוֹנָם", "פֵּירוֹת", "בְּנֵי", "זוֹ", "הַמְּדִינָה", "עָלַי.", "וְהָיוּ", "שֶׁם", "אַכְסֶנָּאִין", "מוֹכְרִין.", "יִקַּח", "מֵהֶן."]

def route (shmuel stored visitor : Bool) := if shmuel then stored else visitor

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (s v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 7 = ["וְהָיוּ", "שֶׁם", "צְבוּרִים", "בְּסִידָקֵּי.", "יִקַּח", "לָהּ", "מֵהֶן."] ∧
     (words.drop 26).take 6 = ["וְהָיוּ", "שֶׁם", "אַכְסֶנָּאִין", "מוֹכְרִין.", "יִקַּח", "מֵהֶן."]) ∧
    (route true s v ≠ route false s v ↔ s ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence (s v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["קוֹנָם", "פֵּירוֹת", "הָעוֹלָם", "עָלַי."] ∧
     (words.drop 20).take 6 = ["קוֹנָם", "פֵּירוֹת", "בְּנֵי", "זוֹ", "הַמְּדִינָה", "עָלַי."]) ∧
    ((∀ r : Bool, route r s v = true) ↔ s = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.TwoSourcesForTheFruitPurchase
