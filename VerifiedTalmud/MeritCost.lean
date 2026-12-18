import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MeritCost
open Catalog
set_option autoImplicit false

def outcome (p : Person) (m : Prop) (a b : Nat) := p=«rabbi-yannai» ∧ ((m → b<a) ∧ (¬m → b=a))

def attribution4 : List String := ["ר'", "ינאי", "בדיק", "ועבר", "ר'", "ינאי", "לטעמיה", "דאמר", "לעולם", "אל", "יעמוד", "אדם", "במקום", "סכנה", "לומר", "שעושין", "לו", "נס", "שמא", "אין", "עושים", "לו", "נס", "ואם", "עושין", "לו", "נס", "מנכין", "לו", "מזכיותיו", "אמר", "רבי", "חנין", "מאי", "קראה", "(בראשית", "לב,", "יא)", "קטנתי", "מכל", "החסדים", "ומכל", "האמת", "רבי", "זירא", "ביומא", "דשותא", "לא", "נפיק", "לביני", "דיקלא"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((attribution4.drop 31).take 2 = ["רבי", "חנין"]) else
  if p = «rav-zera» then decide ((attribution4.drop 43).take 2 = ["רבי", "זירא"]) else
  if p = «jacob» then decide ((attribution4.drop 38).take 3 = ["קטנתי", "מכל", "החסדים"]) else
  false

theorem dilemma (m n : Prop) (a b c : Nat) (x : outcome «rabbi-yannai» m a b) (y : outcome «rabbi-yannai» n b c) : (participant «rebbi-hanin» = true ∧
     participant «rav-zera» = true ∧
     participant «jacob» = true) ∧
    ((a=c ↔ ¬m ∧ ¬n) ∧ (m ∨ n → c<a)) := by
  refine ⟨by decide, ?_⟩
  unfold outcome at *
  grind

theorem twice (a b c : Nat) (x : outcome «rabbi-yannai» True a b) (y : outcome «rabbi-yannai» True b c) : (participant «rebbi-hanin» = true ∧
     participant «rav-zera» = true ∧
     participant «jacob» = true) ∧
    (2≤a-c ∧ ¬outcome «rabbi-yannai» True c a) := by
  refine ⟨by decide, ?_⟩
  unfold outcome at *
  grind

end Talmud.MeritCost
