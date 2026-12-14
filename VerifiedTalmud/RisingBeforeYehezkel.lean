import VerifiedTalmud.Catalog
/-! 33b:5. Record the relation implied by Shmuel’s instruction and the Talmud’s identification of the father. Shmuel rose before Rav Yeḥezkel as a man of deeds. The model records no kinship for him. -/
namespace Talmud.RisingBeforeYehezkel
open Catalog

def words : List String := ["איבעיא", "להו", "בנו", "והוא", "רבו", "מהו", "לעמוד", "מפני", "אביו", "ת\"ש", "דאמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "קום", "מקמי", "אבוך", "שאני", "רב", "יחזקאל", "דבעל", "מעשים", "הוה", "דאפילו", "מר", "שמואל", "נמי", "קאים", "מקמיה"]

abbrev father (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav-yechezkel» else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["לרב", "יהודה"]) else
  if p = «rav-yechezkel» then decide ((words.drop 21).take 1 = ["יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yechezkel» = true ∧
     (words.drop 16).take 3 = ["קום", "מקמי", "אבוך"] ∧
     (words.drop 19).take 3 = ["שאני", "רב", "יחזקאל"]) ∧
    (father «rav-yehudah-b-yechezkel» = some «rav-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yechezkel» = true ∧
     (words.drop 25).take 6 = ["דאפילו", "מר", "שמואל", "נמי", "קאים", "מקמיה"]) ∧
    (father «shmuel-(amora)» = none ∧ father «rav-yehudah-b-yechezkel» ≠ father «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RisingBeforeYehezkel
