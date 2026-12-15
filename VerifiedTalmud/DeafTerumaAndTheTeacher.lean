import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:3. The first flag marks the view of Rabbi Meir, the second a separation made ab initio. On this answer Rabbi Yehuda holds like his teacher: a deaf person may not separate ab initio, but after the fact it is valid. The flags are as above. The baraita that lets a deaf person separate teruma even ab initio is ascribed to Rabbi Meir (ר״מ), for whom everything depends on intent. -/
namespace Talmud.DeafTerumaAndTheTeacher
open Catalog

def words : List String := ["השתא", "דאתית", "להכי", "אפילו", "תימא", "רבי", "יהודה", "כרביה", "סבירא", "ליה", "והא", "דתני", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "ר\"מ", "היא:"]

abbrev deafMaySeparate (followsMeir abInitio : Bool) : Bool := followsMeir || !abInitio

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 4 = ["אפילו", "תימא", "רבי", "יהודה"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 12).take 6 = ["יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["ר\"מ", "היא:"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["אפילו", "תימא", "רבי", "יהודה", "כרביה", "סבירא", "ליה"]) ∧
    (deafMaySeparate false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 8 = ["והא", "דתני", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"]) ∧
    (deafMaySeparate true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DeafTerumaAndTheTeacher
