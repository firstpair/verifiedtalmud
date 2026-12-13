import VerifiedTalmud.Catalog
/-! 3:6:10. Rabbi Ḥiyya cites Rabbi Yoḥanan and the comparison with Rabbi Shimon’s sale. Model the two stated grounds for ordinary status separately. Each alone supports that conclusion, so the result cannot identify which ground was present. Relative to testing only for an ordinary portion in the barrel, the added ground changes coverage precisely where the portion is absent but the seller expressly reserves the jar. This compares the examples without deciding other cases. -/
namespace Talmud.HiyyaOnTheBarrelAndItsContents
open Catalog

def words : List String := ["אָמַר", "רְבִיעִית", "חוּלִין", "יֵשׁ", "לִי", "בְּחָבִית", "זוֹ", "יָצָא", "קַנְקַן", "לְחוּלִין.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מַתְנִיתָה", "אָמְרָה", "כֵן", "רִבִִּי", "שִׁמְעוֹן", "אוֹמֵר", "אַף", "הָאוֹמֵר", "לַחֲבֵירוֹ", "חָבִית", "זוֹ", "אֲנִי", "מוֹכֵר", "לָךְ", "חוּץ", "מִקַּנְקִַַנָּהּ", "יָצָא", "קַנְקַן", "לְחוּלִין."]

def citedGround (portion excluded : Bool) := portion || excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 10).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["רִבִִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 10 = ["אָמַר", "רְבִיעִית", "חוּלִין", "יֵשׁ", "לִי", "בְּחָבִית", "זוֹ", "יָצָא", "קַנְקַן", "לְחוּלִין."] ∧
     (words.drop 24).take 10 = ["חָבִית", "זוֹ", "אֲנִי", "מוֹכֵר", "לָךְ", "חוּץ", "מִקַּנְקִַַנָּהּ", "יָצָא", "קַנְקַן", "לְחוּלִין."]) ∧
    (citedGround true false = citedGround false true ∧ citedGround p (!p) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 6 = ["רִבִִּי", "שִׁמְעוֹן", "אוֹמֵר", "אַף", "הָאוֹמֵר", "לַחֲבֵירוֹ"] ∧
     (words.drop 29).take 5 = ["חוּץ", "מִקַּנְקִַַנָּהּ", "יָצָא", "קַנְקַן", "לְחוּלִין."]) ∧
    (citedGround p e ≠ p ↔ p = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.HiyyaOnTheBarrelAndItsContents
