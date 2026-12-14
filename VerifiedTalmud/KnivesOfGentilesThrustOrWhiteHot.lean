import VerifiedTalmud.Catalog
/-! 5:15:3–4. Level 0 is rinsing, level 1 scalding in boiling water; the flags say the vessel comes from a Gentile and was used with hot food. One is stricter with the absorbed food of Gentiles. The flags say the knife is large and that it was made white hot; the number counts thrusts into the earth. A small knife is cleansed by thrusting it into the earth three times; Rebbi Ba in Rav Yehuda’s name says a large knife needs white heat. Rebbi Ba is the catalog’s Rabbi Abba. -/
namespace Talmud.KnivesOfGentilesThrustOrWhiteHot
open Catalog

def paragraph3 : List String := ["הָכָא", "אַתּ", "אָמַר.", "מַדִּיחָן", "וְהֵן", "טְהוֹרִין.", "וָכָא", "אַתּ", "אָמַר.", "מַגְעִילָן", "בַּחַמִּין.", "חוֹמֶר", "הוּא", "בְגִיעוּלֵי", "גּוֹיִם."]
def paragraph4 : List String := ["סַכִּין", "תּוֹחְבָהּ", "בָּאָרֶץ", "ג׳", "פְעָמִים", "וְדַייוֹ.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה.", "הָדָא", "דְתֵימַר", "בְּסַכִּין", "קְטַנָּה.", "אֲבָל", "בְּסַכִּין", "גְּדוֹלָה", "צְרִיכָה", "לִיבּוּן.", "וְהַלִּיבּוּן", "צָרִיךְ", "שֶׁיְּהוּ", "נִיצּוֹצוֹת", "מְנַתְּזִין", "מִמֶּנָּה."]

def words : List String := paragraph3 ++ paragraph4
abbrev cleanseLevel (gentileVessel usedHot : Bool) : Nat := if gentileVessel && usedHot then 1 else 0
abbrev knifePure (large whiteHot : Bool) (thrusts : Nat) : Bool := if large then whiteHot else decide (thrusts ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 21).take 3 = ["רִבִּי", "בָּא", "בְשֵׁם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 3 = ["בְשֵׁם", "רַב", "יְהוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 4 = ["חוֹמֶר", "הוּא", "בְגִיעוּלֵי", "גּוֹיִם."]) ∧
    (cleanseLevel true true = 1 ∧ cleanseLevel false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 9 = ["הָדָא", "דְתֵימַר", "בְּסַכִּין", "קְטַנָּה.", "אֲבָל", "בְּסַכִּין", "גְּדוֹלָה", "צְרִיכָה", "לִיבּוּן."]) ∧
    (knifePure false false 3 = true ∧ knifePure false false 2 = false ∧ knifePure true false 3 = false ∧ knifePure true true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnivesOfGentilesThrustOrWhiteHot
