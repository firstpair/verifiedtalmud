import VerifiedTalmud.Catalog
/-! 8:2:1. The Mishnah: enough rope to make a handle for a box. The string names the material; the flag marks Rebbi Jehudah’s view. Bast: enough for a hanger of a sieve; Rebbi Jehudah says enough to take a child’s shoe measure. -/
namespace Talmud.CountingRopeBastAndShoe
open Catalog

def words : List String := ["משנה:", "הַמּוֹצִיא", "חֶבֶל", "כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "אוֹזֶן", "לַקוּפָּה.", "גֶּמִי", "כְּדֵי", "לַעֲשׂוֹת", "תְּלַאי", "לְנָפָה", "וְלִכְבָרָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "מִידַּת", "מִנְעָל", "לַקָּטָן.", "נְיָיר", "כְּדֵי", "לִכְתּוֹב", "עָלָיו", "קֶשֶׁר", "מוֹכְסִין.", "הַמּוֹצִיא", "קֶשֶׁר", "מוֹכְסִין", "חַיָיב.", "נְיָיר", "מָחוּק", "כְּדֵי", "לִכְרֹךְ", "עַל", "פִּי", "צְלוֹחִית", "קְטַנָּה", "שֶׁל", "פָּלְיָיטוֹן:"]

abbrev purpose (material : String) (yehuda : Bool) : String := if material = "bast" then (if yehuda then "child shoe measure" else "sieve hanger") else if material = "rope" then "box handle" else "other"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "אוֹזֶן"]) ∧
    (purpose "rope" false = "box handle") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 8 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "מִידַּת", "מִנְעָל"]) ∧
    (purpose "bast" true = "child shoe measure" ∧ purpose "bast" false = "sieve hanger") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingRopeBastAndShoe
