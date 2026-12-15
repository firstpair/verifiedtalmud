import VerifiedTalmud.Catalog
/-! 11a:8–9. The first flag marks a woman in the period of the blood of purity, the second a virgin whose blood is pure. Either is exempt; any other woman uses them. The first flag marks a priestess eating teruma, the second Rabbi Yehuda’s view. On his view she examines herself also when she finishes eating. -/
namespace Talmud.ExaminationClothsAndThePriestlyDaughters
open Catalog

def paragraph8 : List String := ["ומשמשת", "בעדים", "חוץ", "מיושבת", "על", "דם", "טוהר", "ובתולה", "שדמיה", "טהורים"]
def paragraph9 : List String := ["ופעמים", "צריכה", "להיות", "בודקת", "שחרית", "ובין", "השמשות", "ובשעה", "שהיא", "עוברת", "לשמש", "את", "ביתה", "יתירות", "עליהן", "כהנות", "בשעה", "שהן", "אוכלות", "בתרומה", "רבי", "יהודה", "אומר", "אף", "בשעת", "עברתן", "מלאכול", "בתרומה"]

def words : List String := paragraph8 ++ paragraph9
abbrev usesCloths (bloodOfPurity virgin : Bool) : Bool := !bloodOfPurity && !virgin
abbrev examinesAfterEating (priestess yehudaView : Bool) : Bool := priestess && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["ומשמשת", "בעדים", "חוץ", "מיושבת", "על", "דם", "טוהר"]) ∧
    (usesCloths true v = false ∧ usesCloths false false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 5 = ["אף", "בשעת", "עברתן", "מלאכול", "בתרומה"]) ∧
    (examinesAfterEating true y = y ∧ examinesAfterEating false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ExaminationClothsAndThePriestlyDaughters
