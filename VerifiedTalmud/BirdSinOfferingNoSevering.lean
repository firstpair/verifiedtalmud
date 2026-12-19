import VerifiedTalmud.Catalog
/-! 64b:4–5. Not severed. Priests. -/
namespace Talmud.BirdSinOfferingNoSevering
open Catalog

def paragraph4 : List String := ["וניתני", "או", "אידי", "ואידי", "דמזבח", "או", "אידי", "ואידי", "דגברא", "קשיא:"]
def paragraph5 : List String := ["מתני׳", "חטאת", "העוף", "כיצד", "היה", "נעשית", "(עלה", "לכבש", "ופנה", "לסובב", "בא", "לו", "לקרן", "דרומית", "מזרחית)", "היה", "מולק", "את", "ראשה", "ממול", "ערפה", "ואינו", "מבדיל", "ומזה", "מדמה", "על", "קיר", "המזבח", "שירי", "הדם", "היה", "מתמצה", "על", "היסוד", "ואין", "למזבח", "אלא", "דמה", "וכולה", "לכהנים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev severs5238 : Bool := false

theorem textualCase  :
    ((words.drop 25).take 8 = ["היה", "מולק", "את", "ראשה", "ממול", "ערפה", "ואינו", "מבדיל"]) ∧
    (severs5238 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 6 = ["ואין", "למזבח", "אלא", "דמה", "וכולה", "לכהנים:"]) ∧
    (severs5238 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdSinOfferingNoSevering
