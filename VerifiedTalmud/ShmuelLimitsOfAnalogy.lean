import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:10:6. Under the restriction reported in Shmuel’s name, comparison alone cannot settle the supplementation question. A direct ground would be unaffected. The final question about applying the restriction here matters only if the proposed support depends on an analogy and lacks a direct ground. -/
namespace Talmud.ShmuelLimitsOfAnalogy
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "רִבִּי", "שְׁמוּאֵל", "בָּעֵי.", "הוּזְּמוּ", "מָהוּ", "שֶׁיְּשַׁלְּימוּ.", "אוֹ", "יָיבֹא", "כַיי", "דְאָמַר", "רִבִּי", "בָּא", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "אֵין", "לוֹמְדִין", "דָּבָר", "מִדָּבָר", "בְּעֵדִים", "זוֹמְמִין.", "וָכָא", "כֵן."]

def warranted (direct comparison excluded : Bool) := direct || (comparison && !excluded)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rebbi-samuel» then decide ((words.drop 2).take 3 = ["רִבִּי", "שְׁמוּאֵל", "בָּעֵי."]) else
  if p = «rabbi-abba» then decide ((words.drop 12).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase (d c : Bool) :
    (participant «rav-aha» = true ∧
     participant «rebbi-samuel» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["הוּזְּמוּ", "מָהוּ", "שֶׁיְּשַׁלְּימוּ."] ∧
     (words.drop 18).take 6 = ["אֵין", "לוֹמְדִין", "דָּבָר", "מִדָּבָר", "בְּעֵדִים", "זוֹמְמִין."]) ∧
    (warranted d c true = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (d c : Bool) :
    (participant «rav-aha» = true ∧
     participant «rebbi-samuel» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 8 = ["אֵין", "לוֹמְדִין", "דָּבָר", "מִדָּבָר", "בְּעֵדִים", "זוֹמְמִין.", "וָכָא", "כֵן."]) ∧
    (warranted d c true ≠ warranted d c false ↔ c = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.ShmuelLimitsOfAnalogy
