import VerifiedTalmud.Catalog
/-! 5:3:6. In the name of Samuel: כלאים is read as diverse kinds, a house where one hides kilayim. The flags mark kilayim and a house. Rebbi Abin is linked to rabbi-avin-(ravin), whose aliases include Rebbi Abin; Samuel is the Amora. In the name of Samuel, the Amora. -/
namespace Talmud.HiddenInPrisonHouses
open Catalog

def words : List String := ["רִבִּי", "אָבִין", "בְּשֵׁם", "שְׁמוּאֵל", "וּבְבָתֵּי", "כְלָאִים", "הוּחְבָּאוּ.", "בַּיִת", "שְׁמַּחְבִּיאִין", "בּוֹ", "אֶת", "הַכִּלְאַיִם."]

abbrev hidingPlace (diverseKinds : Bool) (house : Bool) : Bool := diverseKinds && house
abbrev source (p : Person) : Option Person := if p = «rabbi-avin-(ravin)» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 0).take 3 = ["רִבִּי", "אָבִין", "בְּשֵׁם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["בְּשֵׁם", "שְׁמוּאֵל"]) else
  false

theorem textualCase (k h : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["וּבְבָתֵּי", "כְלָאִים", "הוּחְבָּאוּ."]) ∧
    (hidingPlace k h = true ↔ (k = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["בַּיִת", "שְׁמַּחְבִּיאִין", "בּוֹ", "אֶת", "הַכִּלְאַיִם."]) ∧
    (source «rabbi-avin-(ravin)» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiddenInPrisonHouses
