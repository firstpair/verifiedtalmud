import VerifiedTalmud.Catalog
/-! 46a:13–14. The flag marks the incident in Sidon cited in the mishna; Rabbi Yose, son of Rabbi Yehuda, reports it. The first flag marks that he vowed, the second that she vowed. The mishna’s prohibition applies when she vowed; when he vowed he may take her back, as the Sages allowed in Sidon for the betterment of the world. -/
namespace Talmud.VowToDivorceInSidon
open Catalog

def paragraph13 : List String := ["א\"ר", "יוסי", "בר'", "יהודה", "מעשה", "בצידן", "וכו:", "מאי", "תנא", "דקתני", "מעשה"]
def paragraph14 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "בד\"א", "כשנדרה", "היא", "אבל", "נדר", "איהו", "יחזיר", "ואמר", "רבי", "יוסי", "ברבי", "יהודה", "מעשה", "נמי", "בצידן", "באחד", "שאמר", "לאשתו", "קונם", "אם", "איני", "מגרשיך", "וגירשה", "והתירו", "לו", "חכמים", "שיחזירנה", "מפני", "תיקון", "העולם"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayRemarry (heVowed sheVowed : Bool) := heVowed && !sheVowed
def reporterOf (sidonIncident : Bool) : Option Person := if sidonIncident then some «rabbi-yose-b-yehudah» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 23).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 4).take 2 = ["מעשה", "בצידן"]) ∧
    (reporterOf true = some «rabbi-yose-b-yehudah» ∧ reporterOf false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 15).take 7 = ["בד\"א", "כשנדרה", "היא", "אבל", "נדר", "איהו", "יחזיר"]) ∧
    (mayRemarry true false = true ∧ mayRemarry false s = false ∧ mayRemarry h true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.VowToDivorceInSidon
