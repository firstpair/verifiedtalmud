import VerifiedTalmud.Catalog
/-! 61a:6. The flag says whether Cuthean. Yes. -/
namespace Talmud.CutheansNoNaziriteVows
open Catalog

def words : List String := ["מתני׳", "הכותים", "אין", "להם", "נזירות", "נשים", "ועבדים", "יש", "להן", "נזירות", "חומר", "בנשים", "מבעבדים", "שהוא", "כופה", "את", "עבדו", "ואינו", "כופה", "את", "אשתו:"]

abbrev nazirite4332 (cuthean : Bool) : Bool := !cuthean

theorem textualCase  :
    ((words.drop 1).take 4 = ["הכותים", "אין", "להם", "נזירות"]) ∧
    (nazirite4332 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["נשים", "ועבדים", "יש", "להן", "נזירות"]) ∧
    (nazirite4332 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CutheansNoNaziriteVows
