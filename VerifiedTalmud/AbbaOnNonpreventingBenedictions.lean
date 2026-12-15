import VerifiedTalmud.Catalog
/-! 2:1:2. Abba infers that their absence does not invalidate an otherwise valid recitation. Keep all other conditions fixed. This isolates validity and says nothing about an independent duty to recite blessings. -/
namespace Talmud.AbbaOnNonpreventingBenedictions
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "בָּא", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "הַבְּרָכוֹת", "מְעַכְּבוֹת."]

abbrev stands (otherwiseValid _blessings : Bool) := otherwiseValid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 8 = ["אָמַר", "רִבִּי", "בָּא", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "הַבְּרָכוֹת", "מְעַכְּבוֹת."]) ∧
    (stands true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 3 = ["שֶׁאֵין", "הַבְּרָכוֹת", "מְעַכְּבוֹת."]) ∧
    (stands v true = stands v false ∧ stands v false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AbbaOnNonpreventingBenedictions
