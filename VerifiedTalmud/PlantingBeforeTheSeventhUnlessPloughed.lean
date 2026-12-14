import VerifiedTalmud.Catalog
/-! 2:4:2. The first flag marks the unadvertised case the Mishnah speaks of; the second marks a purpose that is evident, such as prior ploughing. An evident purpose lifts the ban whatever else is true of the case. -/
namespace Talmud.PlantingBeforeTheSeventhUnlessPloughed
open Catalog

def words : List String := ["הלכה:", "אֵין", "נוֹטְעִין", "וְאֵין", "מַרְכִּיבִין", "כו׳.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "יוֹסֵה", "בַּר", "זִימְרָא", "מַתְנִיתָא", "בִסְתָם", "הָא", "דָבָר", "בָּרִיא", "שֶׁחָרַשׁ", "מוּתָּר."]

abbrev plantingForbidden (unadvertised evidentPurpose : Bool) := unadvertised && !evidentPurpose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rebbi-yose-b-zemina» then decide ((words.drop 9).take 4 = ["רִבִּי", "יוֹסֵה", "בַּר", "זִימְרָא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-zemina» = true ∧
     (words.drop 13).take 2 = ["מַתְנִיתָא", "בִסְתָם"]) ∧
    (plantingForbidden true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-zemina» = true ∧
     (words.drop 15).take 5 = ["הָא", "דָבָר", "בָּרִיא", "שֶׁחָרַשׁ", "מוּתָּר."]) ∧
    (plantingForbidden u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PlantingBeforeTheSeventhUnlessPloughed
