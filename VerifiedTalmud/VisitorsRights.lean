import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VisitorsRights
open Catalog
set_option autoImplicit false

/- Restrict to local authority to sell. Let visitors have an
   independent claim unless they attend under the founder's authority. -/
def controls (p : Person) (outsiders dependent : Prop) :=
  ¬outsiders ∨ (p = «rav-ashi» ∧ dependent)

def attribution6 : List String := ["בית", "הכנסת", "לוקחין", "תיבה:", "אמר", "רבי", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "לא", "שנו", "אלא", "בית", "הכנסת", "של", "כפרים", "אבל", "בית", "הכנסת", "של", "כרכין", "כיון", "דמעלמא", "אתו", "ליה", "לא", "מצו", "מזבני", "ליה", "דהוה", "ליה", "דרבים"]
def attribution8 : List String := ["מיתיבי", "א\"ר", "יהודה", "מעשה", "בבית", "הכנסת", "של", "טורסיים", "שהיה", "בירושלים", "שמכרוה", "לרבי", "אליעזר", "ועשה", "בה", "כל", "צרכיו", "והא", "התם", "דכרכים", "הוה", "ההיא", "בי", "כנישתא", "זוטי", "הוה", "ואינהו", "עבדוה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution6.drop 5).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((attribution6.drop 9).take 2 = ["א\"ר", "יונתן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 1).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution8.drop 11).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem exception (o d : Prop) :
    (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (controls «rav-ashi» o d ∧ ¬(¬o) ↔ o ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold controls
  grind

theorem visitors_alone (f : Prop → Prop) :
    (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬∀ o d, controls «rav-ashi» o d ↔ f o) := by
  refine ⟨by decide, ?_⟩
  intro h
  have a := h True True
  have b := h True False
  simp [controls] at a b
  exact b a

end Talmud.VisitorsRights
