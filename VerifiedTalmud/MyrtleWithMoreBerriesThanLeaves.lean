import VerifiedTalmud.Catalog
/-! 32b:13. A myrtle whose berries outnumber its leaves is unfit; once thinned so they no longer outnumber them it is fit. The numbers count berries and leaves. One may not diminish them on the Festival itself; the flags mark the Festival and doing it before. -/
namespace Talmud.MyrtleWithMoreBerriesThanLeaves
open Catalog

def words : List String := ["מתני׳", "הדס", "הגזול", "והיבש", "פסול", "של", "אשרה", "ושל", "עיר", "הנדחת", "פסול", "נקטם", "ראשו", "נפרצו", "עליו", "או", "שהיו", "ענביו", "מרובות", "מעליו", "פסול", "ואם", "מיעטן", "כשר", "ואין", "ממעטין", "בי\"ט:"]

abbrev myrtleFit (berries leaves : Nat) : Bool := decide (berries ≤ leaves)
abbrev mayThin (festival : Bool) (eve : Bool) : Bool := eve && !festival

theorem textualCase  :
    ((words.drop 15).take 6 = ["או", "שהיו", "ענביו", "מרובות", "מעליו", "פסול"]) ∧
    (myrtleFit 12 10 = false ∧ myrtleFit 9 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 24).take 3 = ["ואין", "ממעטין", "בי\"ט:"]) ∧
    (mayThin true e = false ∧ mayThin false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MyrtleWithMoreBerriesThanLeaves
