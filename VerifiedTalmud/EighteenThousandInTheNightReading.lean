import VerifiedTalmud.Catalog
/-! 3b:13. Within the second account of the night, start with twenty thousand and subtract two thousands as the aligned interpretation explains. Treat the interpretive subtraction as a premise. Keep the other accounts of nighttime activity separate. -/
namespace Talmud.EighteenThousandInTheNightReading
open Catalog

def words : List String := ["ובליליא", "מאי", "עביד", "איבעית", "אימא", "מעין", "יממא", "ואיבעית", "אימא", "רוכב", "על", "כרוב", "קל", "שלו", "ושט", "בשמונה", "עשר", "אלף", "עולמות", "שנאמר", "(תהלים", "סח,", "יח)", "רכב", "אלהים", "רבותים", "אלפי", "שנאן", "אל", "תקרי", "שנאן", "אלא", "שאינן", "ואיבעית", "אימא", "יושב", "ושומע", "שירה", "מפי", "חיות", "שנאמר", "(תהלים", "מב,", "ט)", "יומם", "יצוה", "ה'", "חסדו", "ובלילה", "שירו", "עמי"]

abbrev worlds (thousands : Nat) := 20000 - 1000 * thousands

theorem textualCase  :
    ((words.drop 14).take 5 = ["ושט", "בשמונה", "עשר", "אלף", "עולמות"] ∧
     (words.drop 23).take 5 = ["רכב", "אלהים", "רבותים", "אלפי", "שנאן"]) ∧
    (worlds 2 = 18000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 28).take 5 = ["אל", "תקרי", "שנאן", "אלא", "שאינן"]) ∧
    (worlds n = 18000 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold worlds; omega

end Talmud.EighteenThousandInTheNightReading
