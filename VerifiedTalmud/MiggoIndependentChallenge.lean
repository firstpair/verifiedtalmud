import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 16a:12-13. Rabbi Yehoshua distinguishes the uncontested field from a claim responding to an independently visible problem in his exchange with Rabban Gamliel.
MODEL: Track only support from a better available claim. Compare the two examples using an independent trigger for inquiry, not a general rule of witness credibility.
-/
namespace Talmud.MiggoIndependentChallenge
open Catalog

def test (v : Person) (b t : Prop) := b ∧ (v=«rabban-gamliel» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ ¬t)

def attribution12 : List String := ["ר\"ג", "ור\"א", "אומרים", "נאמנת", "ור'", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "דמגו", "דאי", "בעיא", "אמרה", "מוכת", "עץ", "אני", "תחתיך", "דלא", "קא", "פסלה", "נפשה", "מכהונה", "וקאמרה", "נאנסתי", "דקא", "פסלה", "נפשה", "מכהונה", "משום", "הכי", "קאמר", "ר\"ג", "דמהימנא", "וקאמר", "רבי", "יהושע", "לר\"ג", "בהאי", "מגו", "דהכא", "מודינא", "לך", "בההוא", "מגו", "דהתם", "פליגנא", "עילווך"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution12.drop 1).take 1 = ["ור\"א"]) else
  false

theorem criterion (b t : Prop) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (test «rabban-gamliel» b t ∧ ¬test «rabbi-yehoshua-b-hananyah» b t ↔ b ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»] at * <;> grind

theorem boundary (b t : Prop) (h : ¬test «rabbi-yehoshua-b-hananyah» b t) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» b False ↔ test «rabban-gamliel» b t ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»] at * <;> grind

end Talmud.MiggoIndependentChallenge
