import VerifiedTalmud.Catalog
/-! 30a:1–2. The first flag tracks substitution given the stated assumption about forgery. The second tracks the prohibition for aluntit unless already prepared by a Jew. The permission accompanies anomlin. The bathhouse beverage is aluntit. -/
namespace Talmud.OneSealAndPreparedAluntit
open Catalog

def paragraph1 : List String := ["איחלופי", "כיון", "דאיכא", "חותם", "אחד", "לא", "טרח", "ומזייף"]
def paragraph2 : List String := ["ת\"ר", "יין", "מבושל", "ואלונתית", "של", "עובדי", "כוכבים", "אסורין", "אלונתית", "כברייתא", "מותרת", "ואיזו", "היא", "אלונתית", "כדתנן", "גבי", "שבת", "עושין", "אנומלין", "ואין", "עושין", "אלונתית", "ואיזו", "היא", "אנומלין", "ואיזו", "היא", "אלונתית", "אנומלין", "יין", "ודבש", "ופלפלין", "אלונתית", "יין", "ישן", "ומים", "צלולין", "ואפרסמון", "דעבדי", "לבי", "מסותא"]

def words : List String := paragraph1 ++ paragraph2
abbrev concerns374 (sealedWine prepared : Bool) := (!sealedWine, !prepared)
abbrev drinks374 (bath : Bool) := if bath then (["aged wine","clear water","balsam"],false) else (["wine","honey","pepper"],true)

theorem textualCase (s p : Bool) :
    ((words.drop 1).take 7 = ["כיון", "דאיכא", "חותם", "אחד", "לא", "טרח", "ומזייף"] ∧
     (words.drop 16).take 3 = ["אלונתית", "כברייתא", "מותרת"]) ∧
    (concerns374 s p = (false,false) ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence  :
    ((words.drop 25).take 5 = ["עושין", "אנומלין", "ואין", "עושין", "אלונתית"] ∧
     (words.drop 36).take 10 = ["אנומלין", "יין", "ודבש", "ופלפלין", "אלונתית", "יין", "ישן", "ומים", "צלולין", "ואפרסמון"]) ∧
    (drinks374 false = (["wine","honey","pepper"],true) ∧ drinks374 true = (["aged wine","clear water","balsam"],false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneSealAndPreparedAluntit
