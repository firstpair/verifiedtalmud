import VerifiedTalmud.Catalog
/-! 12b:11. The first flag marks repentance, the second the sinner treated as wicked. Without repentance the sacrifice of the wicked is an abomination. The first flag marks transgressing a positive mitzva, the second repentance. He does not move from there before he is forgiven, so the mishna’s case is puzzling. -/
namespace Talmud.RepentanceForAPositiveMitzva
open Catalog

def words : List String := ["האי", "עשה", "ה\"ד", "אי", "דלא", "עבד", "תשובה", "(משלי", "כא,", "כז)", "זבח", "רשעים", "תועבה", "אי", "דעבד", "תשובה", "כל", "יומא", "נמי", "דתניא", "עבר", "על", "מצות", "עשה", "ועשה", "תשובה", "לא", "זז", "משם", "עד", "שמוחלין", "לו"]

abbrev offeringAccepted (repented wicked : Bool) : Bool := repented && !wicked
abbrev forgivenAtOnce (positiveMitzva repented : Bool) : Bool := positiveMitzva && repented

theorem textualCase (w : Bool) :
    ((words.drop 3).take 4 = ["אי", "דלא", "עבד", "תשובה"]) ∧
    (offeringAccepted false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 6 = ["לא", "זז", "משם", "עד", "שמוחלין", "לו"]) ∧
    (forgivenAtOnce true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepentanceForAPositiveMitzva
