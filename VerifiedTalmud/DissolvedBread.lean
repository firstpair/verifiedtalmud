import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DissolvedBread
open Catalog

/- SOURCE: Pesachim 35a:12–15.
MODELING: Pappa’s proposed link from leaven liability to matza eligibility faces Huna son of Yehoshua’s dissolved-bread objection. Test the proposed restriction to undissolved forms as a hypothetical repair, separate from Idi’s fruit-liquid account. -/

def counter (p : Person) (liable : Prop) (eligible : Prop) (dissolved : Prop) := p=«rav-pappa» ∧ (liable ∧ ¬eligible ∧ ¬dissolved)

def attribution12 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "ריש", "לקיש", "עיסה", "שנילושה", "ביין", "ושמן", "ודבש", "אין", "חייבין", "על", "חימוצה", "כרת", "יתיב", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "קמיה", "דרב", "אידי", "בר", "אבין", "ויתיב", "רב", "אידי", "בר", "אבין", "וקא", "מנמנם", "א\"ל", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "מאי", "טעמא", "דריש", "לקיש"]
def attribution14 : List String := ["איתיביה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "המחהו", "וגמעו", "אם", "חמץ", "הוא", "ענוש", "כרת", "ואם", "מצה", "הוא", "אין", "אדם", "יוצא", "ידי", "חובתו", "בפסח", "והא", "הכא", "דאין", "אדם", "יוצא", "ידי", "חובתו", "במצה", "וחייבין", "על", "חימוצו", "כרת"]
def attribution15 : List String := ["איתער", "בהו", "רב", "אידי", "בר", "אבין", "אמר", "להו", "דרדקי", "היינו", "טעמא", "דריש", "לקיש", "משום", "דהוו", "להו", "מי", "פירות"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution12.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution12.drop 6).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((attribution14.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution15.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem criterion (liable : Prop) (eligible : Prop) (dissolved : Prop) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true) ∧
    (liable ∧ ¬eligible ∧ ¬counter «rav-pappa» liable eligible dissolved ↔ liable ∧ ¬eligible ∧ dissolved) := by
  refine ⟨by decide, ?_⟩
  unfold counter at *
  grind

theorem consequence (liable : Prop) (eligible : Prop) (dissolved : Prop) (h : ¬dissolved) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true) ∧
    (¬counter «rav-pappa» liable eligible dissolved ↔ (liable → eligible)) := by
  refine ⟨by decide, ?_⟩
  unfold counter at *
  grind

end Talmud.DissolvedBread
