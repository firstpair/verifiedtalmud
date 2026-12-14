import VerifiedTalmud.Catalog
/-! 19a:8–9. The flags mark sanctification for all time and blood sprinkled before the Temple was destroyed. If it held forever, every firstborn would be eaten in Jerusalem. Even if the sanctity lapsed, a firstborn whose blood was sprinkled before the destruction has its meat compared to its blood. -/
namespace Talmud.FirstbornWhoseBloodWasSprinkled
open Catalog

def paragraph8 : List String := ["ומאי", "קסבר", "אי", "קסבר", "קדושה", "ראשונה", "קדשה", "לשעתה", "וקדשה", "לעתיד", "לבא", "אפי'", "בכור", "נמי", "אי", "קסבר", "קדושה", "ראשונה", "קדשה", "לשעתה", "ולא", "קדשה", "לעתיד", "לבא", "אפילו", "בכור", "נמי", "תבעי"]
def paragraph9 : List String := ["אמר", "רבינא", "לעולם", "קסבר", "קדשה", "לשעתה", "ולא", "קדשה", "לעתיד", "לבא", "והכא", "בבכור", "שנזרק", "דמו", "קודם", "חורבן", "הבית", "וחרב", "הבית", "ועדיין", "בשרו", "קיים", "ומקשינן", "בשרו", "לדמו", "מה", "דמו", "במזבח", "אף", "בשרו", "במזבח", "ומקיש", "מעשר", "לבכור"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustEatInJerusalem (sanctifiedForever bloodBeforeDestruction : Bool) := sanctifiedForever || bloodBeforeDestruction

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 29).take 1 = ["רבינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 3 = ["וקדשה", "לעתיד", "לבא"]) ∧
    (mustEatInJerusalem true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 39).take 6 = ["בבכור", "שנזרק", "דמו", "קודם", "חורבן", "הבית"]) ∧
    (mustEatInJerusalem false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstbornWhoseBloodWasSprinkled
