import VerifiedTalmud.Catalog
/-! 9a:8. The first flag marks a petition by one person, the second by many. Rabbi Yoḥanan reads the singular “for you” as granting rain even to an individual. The flags are as before. The plural “for you” of the manna verse gives sustenance only for many. -/
namespace Talmud.RainForOneSustenanceForMany
open Catalog

def words : List String := ["(א\"ר", "יוחנן", "מטר", "בשביל", "יחיד", "פרנסה", "בשביל", "רבים", "מטר", "בשביל", "יחיד", "דכתיב", "(דברים", "כח,", "יב)", "יפתח", "ה'", "לך", "את", "אוצרו", "הטוב", "לתת", "מטר", "ארצך", "פרנסה", "בשביל", "רבים", "דכתיב", "(שמות", "טז,", "ד)", "הנני", "ממטיר", "לכם", "לחם"]

abbrev rainGranted (forIndividual forMany : Bool) := forIndividual || forMany
abbrev sustenanceGranted (forIndividual forMany : Bool) := forMany || (forIndividual && forMany)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["יוחנן", "מטר", "בשביל", "יחיד"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 9 = ["יפתח", "ה'", "לך", "את", "אוצרו", "הטוב", "לתת", "מטר", "ארצך"]) ∧
    (rainGranted true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 4 = ["הנני", "ממטיר", "לכם", "לחם"]) ∧
    (sustenanceGranted i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RainForOneSustenanceForMany
