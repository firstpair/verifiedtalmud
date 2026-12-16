import VerifiedTalmud.Catalog
/-! 86a:4. Assume repentance throughout. In this baraita both the positive command and the prohibition linked to a corrective act reach atonement without waiting for Yom Kippur. The baraita treats repentance as suspending punishment in each of the three cases. The model records completion of atonement on Yom Kippur. -/
namespace Talmud.RepentanceAndSuspendedJudgment
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "על", "מה", "תשובה", "מכפרת", "על", "עשה", "ועל", "לא", "תעשה", "שניתק", "לעשה", "ועל", "מה", "תשובה", "תולה", "ויוה\"כ", "מכפר", "על", "כריתות", "ועל", "מיתות", "בית", "דין", "ועל", "לא", "תעשה", "גמור"]

abbrev immediate343 := ["positive","rectifiable"]
abbrev suspended343 := ["karet","court penalty","ordinary prohibition"]
abbrev atoned343 (kind : String) (day : Bool) := immediate343.contains kind || (day && suspended343.contains kind)

theorem textualCase (d : Bool) :
    ((words.drop 7).take 7 = ["על", "עשה", "ועל", "לא", "תעשה", "שניתק", "לעשה"]) ∧
    (immediate343.all (fun k => atoned343 k d) = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 16).take 4 = ["תשובה", "תולה", "ויוה\"כ", "מכפר"] ∧
     (words.drop 20).take 10 = ["על", "כריתות", "ועל", "מיתות", "בית", "דין", "ועל", "לא", "תעשה", "גמור"]) ∧
    (suspended343.length = 3 ∧ suspended343.all (fun k => !atoned343 k false && atoned343 k true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepentanceAndSuspendedJudgment
