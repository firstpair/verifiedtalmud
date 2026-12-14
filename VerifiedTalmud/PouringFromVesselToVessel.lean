import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10:2:3. The first flag marks pouring from vessel to vessel, the second that Rabbi Yehuda follows his own view on moistening liquid. The mishna speaks of pouring from vessel to vessel. The flags are as above. Otherwise Rabbi Yehuda would contradict his own view, for he holds that liquid moist enough to wet counts. -/
namespace Talmud.PouringFromVesselToVessel
open Catalog

def words : List String := ["רֵישׁ", "לָקִישׁ", "בְּשֵׁם", "לֵוִי", "סוֹכַיָּא.", "בִּמְעָרֶה", "מִכַּד", "לְכַד", "הִיא", "מַתְנִיתָא.", "דִּלֹא", "כֵן", "רִבִּי", "יְהוּדָה", "כְדַעְתֵּיהּ.", "דְּרִבִּי", "יְהוּדָה", "אוֹמֵר.", "מַשְׁקֶה", "טוֹפֵחַ."]

abbrev consistent (vesselToVessel yehudaOwnView : Bool) := vesselToVessel || !yehudaOwnView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["רֵישׁ", "לָקִישׁ", "בְּשֵׁם"]) else
  if p = «levi-of-sokho» then decide ((words.drop 2).take 3 = ["בְּשֵׁם", "לֵוִי", "סוֹכַיָּא."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["דְּרִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «levi-of-sokho» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["בִּמְעָרֶה", "מִכַּד", "לְכַד", "הִיא", "מַתְנִיתָא."]) ∧
    (consistent true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «levi-of-sokho» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["דִּלֹא", "כֵן", "רִבִּי", "יְהוּדָה", "כְדַעְתֵּיהּ."]) ∧
    (consistent false true = false ∧ consistent false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PouringFromVesselToVessel
