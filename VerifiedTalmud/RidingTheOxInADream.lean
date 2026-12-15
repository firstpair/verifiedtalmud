import VerifiedTalmud.Catalog
/-! 56b:16–17. Omen numbers: 2 rising to greatness, 0 death, 1 no omen; flags: he rides the ox, the ox rides him. Greatness when he rides the ox, death when the ox rides him. -/
namespace Talmud.RidingTheOxInADream
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "חמשה", "דברים", "נאמרו", "בשור", "האוכל", "מבשרו", "מתעשר", "נגחו", "הויין", "ליה", "בנים", "שמנגחים", "בתורה", "נשכו", "יסורין", "באים", "עליו", "בעטו", "דרך", "רחוקה", "נזדמנה", "לו", "רכבו", "עולה", "לגדולה"]
def paragraph17 : List String := ["והתניא", "רכבו", "מת", "לא", "קשיא", "הא", "דרכיב", "הוא", "לתורא", "הא", "דרכיב", "תורא", "לדידיה"]

def words : List String := paragraph16 ++ paragraph17
abbrev ridingOmen (heRidesOx oxRidesHim : Bool) : Nat := if heRidesOx then 2 else if oxRidesHim then 0 else 1

theorem textualCase  :
    ((words.drop 24).take 3 = ["רכבו", "עולה", "לגדולה"]) ∧
    (ridingOmen true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 8 = ["הא", "דרכיב", "הוא", "לתורא", "הא", "דרכיב", "תורא", "לדידיה"]) ∧
    (ridingOmen false true = 0 ∧ ridingOmen true false ≠ ridingOmen false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RidingTheOxInADream
