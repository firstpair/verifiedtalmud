import VerifiedTalmud.Catalog
/-! 82a:11. The first flag marks a lamb itself unfit, the second following Rabbi Yoḥanan ben Beroka; 14 stands for immediately on the eve of Passover, 16 for the sixteenth. An unfit lamb is burned at once. The first tanna leaves its form to decay and burns it on the sixteenth; Rabbi Yoḥanan ben Beroka burns it at once, since it has no eaters. -/
namespace Talmud.BurnedOnTheSixteenth
open Catalog

def words : List String := ["מתני׳", "הפסח", "שיצא", "או", "שנטמא", "ישרף", "מיד", "נטמאו", "הבעלים", "או", "שמתו", "תעובר", "צורתו", "וישרף", "בששה", "עשר", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "אף", "זה", "ישרף", "מיד", "לפי", "שאין", "לו", "אוכלין:"]

abbrev burnDay (lambUnfit followsBeroka : Bool) : Nat := if lambUnfit || followsBeroka then 14 else 16

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 19).take 1 = ["ברוקה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 1).take 6 = ["הפסח", "שיצא", "או", "שנטמא", "ישרף", "מיד"]) ∧
    (burnDay true b = 14) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 21).take 4 = ["אף", "זה", "ישרף", "מיד"]) ∧
    (burnDay false true = 14 ∧ burnDay false false = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedOnTheSixteenth
