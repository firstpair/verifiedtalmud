import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RetentionAndMisuse
open Catalog

/- SOURCE: Zevachim 85b:2–3.
MODELING: For the specified lesser offerings encode Yohanan’s prerequisite for misuse and the resolution retaining the portions. Applied denotes the prerequisite blood rite. -/

def position (p : Person) (applied : Prop) (misuse : Prop) (retained : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (misuse → applied) ∧ retained

def attribution2 : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "בעי", "רבי", "יוחנן", "אימורי", "קדשים", "קלים", "שהעלן", "לפני", "זריקת", "דמן", "ירדו", "או", "לא", "ירדו"]
def attribution3 : List String := ["א\"ל", "רבי", "אמי", "ותיבעי", "לך", "מעילה", "א\"ל", "מעילה", "לא", "קמיבעיא", "לי", "דזריקה", "הוא", "דקבעה", "להו", "במעילה", "כי", "קמיבעיא", "ליה", "ירידה", "ופשיט", "לא", "ירדו", "ואין", "בהן", "מעילה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution2.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-ammi» then decide ((attribution3.drop 1).take 2 = ["רבי", "אמי"]) else
  false

theorem counterexample (applied : Prop) (misuse : Prop) (retained : Prop) : (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true) ∧
    (position «rabbi-yochanan-b-napacha» applied misuse retained → ¬applied → ¬(retained → misuse)) := by
  refine ⟨by decide, ?_⟩
  unfold position at *
  grind

theorem limitsAfterFulfillment  : (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true) ∧
    (position «rabbi-yochanan-b-napacha» True True True ∧ position «rabbi-yochanan-b-napacha» True False True) := by
  refine ⟨by decide, ?_⟩
  unfold position at *
  grind

end Talmud.RetentionAndMisuse
