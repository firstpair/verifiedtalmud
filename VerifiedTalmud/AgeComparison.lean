import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AgeComparison
open Catalog
set_option autoImplicit false

def supports (p : Person) (y t : Nat) := p=«rabbi-yose-b-kisma» ∧ (y>t)

def attribution4 : List String := ["תניא", "רבי", "יוסי", "בר", "קיסמא", "אומר", "טבא", "תרי", "מתלת", "ווי", "לה", "לחדא", "דאזלא", "ולא", "אתיא", "מאי", "היא", "א\"ר", "חסדא", "ינקותא", "כי", "אתא", "רב", "דימי", "אמר", "ינקותא", "כלילא", "דוורדא", "סבותא", "כלילא", "דחילפא", "תנא", "משמיה", "דרבי", "מאיר", "דוק", "בככי", "ותשכח", "בניגרי", "שנאמר", "(ירמיהו", "מד,", "יז)", "ונשבע", "לחם", "ונהיה", "טובים", "ורעה", "לא", "ראינו", "א\"ל", "שמואל", "לרב", "יהודה", "שיננא", "שרי", "שקיך", "ועייל", "לחמך", "עד", "ארבעין", "שנין", "מיכלא", "מעלי", "מכאן", "ואילך", "משתי", "מעלי"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution4.drop 18).take 1 = ["חסדא"]) else
  if p = «rav-dimi» then decide ((attribution4.drop 22).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-meir» then decide ((attribution4.drop 33).take 2 = ["דרבי", "מאיר"]) else
  if p = «jeremiah» then decide ((attribution4.drop 40).take 3 = ["(ירמיהו", "מד,", "יז)"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 51).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 52).take 2 = ["לרב", "יהודה"]) else
  false

theorem monotonicity (y t : Nat) (h : supports «rabbi-yose-b-kisma» y t) (f : Nat → Nat) (x : f 2=y) (z : f 3=t) : (participant «rav-chisda» = true ∧
     participant «rav-dimi» = true ∧
     participant «rabbi-meir» = true ∧
     participant «jeremiah» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬(f 2≤f 3) ∧ ¬(∀ a b, a≤b → f a≤f b)) := by
  refine ⟨by decide, ?_⟩
  unfold supports at h
  refine ⟨by omega, ?_⟩
  intro g
  have k := g 2 3 (by decide)
  omega

theorem qualify (y t : Nat) (x : supports «rabbi-yose-b-kisma» y t) : (participant «rav-chisda» = true ∧
     participant «rav-dimi» = true ∧
     participant «rabbi-meir» = true ∧
     participant «jeremiah» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬supports «rabbi-yose-b-kisma» t y ∧ ¬(y=t) ∧ t+1≤y) := by
  refine ⟨by decide, ?_⟩
  unfold supports at *
  grind

end Talmud.AgeComparison
