import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:6–7. Treat wilderness and cliff as additional requirements in the first teaching. Distinguish the two figures of the Flood narrative from the teacher whose school transmits this reading. -/
namespace Talmud.TerrainAndTheSchoolOfYishmael
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "עזאזל", "שיהא", "עז", "וקשה", "יכול", "בישוב", "ת\"ל", "במדבר", "ומנין", "שבצוק", "ת\"ל", "גזירה", "תניא", "אידך", "עזאזל", "קשה", "שבהרים", "וכן", "הוא", "אומר", "(יחזקאל", "יז,", "יג)", "ואת", "אילי", "הארץ", "לקח"]
def paragraph7 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "עזאזל", "שמכפר", "על", "מעשה", "עוזא", "ועזאל"]

def words : List String := paragraph6 ++ paragraph7
abbrev site (rugged desert cliff : Bool) := rugged && desert && cliff
abbrev figures := [«uzza-yoma-67b», «azael-yoma-67b»]

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 22).take 1 = ["(יחזקאל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 32).take 1 = ["ישמעאל"]) else
  if p = «uzza-yoma-67b» then decide ((words.drop 37).take 1 = ["עוזא"]) else
  if p = «azael-yoma-67b» then decide ((words.drop 38).take 1 = ["ועזאל"]) else
  false

theorem textualCase (r d c : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «uzza-yoma-67b» = true ∧
     inPassage «azael-yoma-67b» = true ∧
     (words.drop 3).take 11 = ["שיהא", "עז", "וקשה", "יכול", "בישוב", "ת\"ל", "במדבר", "ומנין", "שבצוק", "ת\"ל", "גזירה"]) ∧
    (r ≠ site r d c ↔ r = true ∧ (d = false ∨ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> cases c <;> decide

theorem consequence  :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «uzza-yoma-67b» = true ∧
     inPassage «azael-yoma-67b» = true ∧
     (words.drop 29).take 10 = ["תנא", "דבי", "ר'", "ישמעאל", "עזאזל", "שמכפר", "על", "מעשה", "עוזא", "ועזאל"]) ∧
    (figures.Nodup ∧ «rabbi-yishmael-b-elisha» ∉ figures) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerrainAndTheSchoolOfYishmael
