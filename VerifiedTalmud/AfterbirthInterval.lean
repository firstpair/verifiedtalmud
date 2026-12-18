import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AfterbirthInterval
open Catalog
set_option autoImplicit false

def ascribe (p : Person) (v : Prop) (d : Nat) := p=«rav» ∧ (1≤d ∧ ((v ∧ d≤10) ∨ d≤3))

def attribution7 : List String := ["יתיב", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "קמיה", "דרב", "כהנא", "ויתיב", "וקאמר", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "שלשה", "ימים", "הראשונים", "תולין", "את", "השליא", "בולד", "מכאן", "ואילך", "חוששין", "לולד", "אחר"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((attribution7.drop 1).take 6 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution7.drop 8).take 2 = ["דרב", "כהנא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 12).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem different (d : Nat) : (participant «rav-yitzhak-b-shmuel-b-marta» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((ascribe «rav» True d ∧ ¬ ascribe «rav» False d) ↔ 4≤d ∧ d≤10) := by
  refine ⟨by decide, ?_⟩
  unfold ascribe at *
  grind

theorem lastDay (v : Prop) (d : Nat) (x : ascribe «rav» v d) : (participant «rav-yitzhak-b-shmuel-b-marta» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬ ascribe «rav» v (d+1) ↔ (v ∧ d=10) ∨ (¬v ∧ d=3)) := by
  refine ⟨by decide, ?_⟩
  unfold ascribe at *
  grind

end Talmud.AfterbirthInterval
