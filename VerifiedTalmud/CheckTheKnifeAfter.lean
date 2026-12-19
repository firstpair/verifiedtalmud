import VerifiedTalmud.Catalog
/-! 3b:1–2. The flag says whether the knife was good. Forbidden. -/
namespace Talmud.CheckTheKnifeAfter
open Catalog

def paragraph1 : List String := ["בודק", "סכין", "ונותן", "לו", "ומותר", "לאכול", "משחיטתו", "אבל", "לא", "בדק", "ונתן", "לו", "לא", "ישחוט", "ואם", "שחט", "בודק", "סכינו", "אחריו", "נמצאת", "סכינו", "יפה", "מותר", "לאכול", "משחיטתו", "ואם", "לאו", "אסור", "לאכול", "משחיטתו"]
def paragraph2 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "דאפילו", "דיעבד", "נמי", "לא", "שמא", "ישהו", "שמא", "ידרסו", "ושמא", "יחלידו", "וכולן", "ששחטו", "אהייא", "אילימא", "אחרש", "שוטה", "וקטן", "עלה", "קאי", "ואם", "שחטו", "מיבעי", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted4280 (knifeGood : Bool) : Bool := knifeGood

theorem textualCase  :
    ((words.drop 19).take 6 = ["נמצאת", "סכינו", "יפה", "מותר", "לאכול", "משחיטתו"]) ∧
    (permitted4280 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["ואם", "לאו", "אסור", "לאכול", "משחיטתו"]) ∧
    (permitted4280 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CheckTheKnifeAfter
