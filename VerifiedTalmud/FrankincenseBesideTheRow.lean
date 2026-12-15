import VerifiedTalmud.Catalog
/-! 62a:13. Meaning 1 is “beside”, 0 literally “upon”. Rabbi (Rabbi Yehuda HaNasi) reads al as beside. The curtain screened “over” the ark yet hung beside it, so al can mean beside. -/
namespace Talmud.FrankincenseBesideTheRow
open Catalog

def words : List String := ["דתניא", "(ויקרא", "כד,", "ז)", "ונתת", "על", "המערכת", "לבונה", "זכה", "רבי", "אומר", "על", "בסמוך", "אתה", "אומר", "על", "בסמוך", "או", "אינו", "אלא", "על", "ממש", "כשהוא", "אומר", "(שמות", "מ,", "ג)", "וסכות", "על", "הארון", "את", "הפרוכת", "הוי", "אומר", "על", "בסמוך:"]

abbrev meaning (rabbiReading : Bool) : Nat := if rabbiReading then 1 else 0
abbrev besideTheArk (m : Nat) : Bool := m == 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 4 = ["רבי", "אומר", "על", "בסמוך"]) ∧
    (meaning true = 1 ∧ meaning false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 5 = ["וסכות", "על", "הארון", "את", "הפרוכת"]) ∧
    (besideTheArk (meaning true) = true ∧ besideTheArk 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrankincenseBesideTheRow
