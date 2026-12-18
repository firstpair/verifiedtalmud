import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 4b:3-4. Rav Sheizevi explains Rabbi Yehuda’s three counts through two fat prohibitions and one sacred-food prohibition.
MODEL: Count distinct grounds in the cited case. Let j select the three-count reading, f the fat grounds and t the total. Keep one further ground fixed. The lower total is given, not a proposed assignment of its verse.
-/
namespace Talmud.SacrificialFatCounts
open Catalog

def test (v w : Person) (j : Prop) (f t : Nat) := v=«rav-sheizvi» ∧ w=«rabbi-yehudah-b-ilai» ∧ (t=f+1 ∧ (j → t=3) ∧ (¬j → t=2))

def attribution4 : List String := ["אמר", "ליה", "רב", "שיזבי", "לרבא", "בשלמא", "לר'", "יהודה", "היינו", "דכתיבי", "קראי", "(ויקרא", "ג,", "יז)", "חקת", "עולם", "(ויקרא", "ז,", "כג)", "כל", "חלב", "שור", "וכשב", "ועז", "לא", "תאכלו", "(ויקרא", "כב,", "י)", "וכל", "זר", "לא", "יאכל", "קדש", "הא", "תלתא", "לאוין", "אלא", "לרבנן", "מ\"ט"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution4.drop 4).take 2 = ["לרבא", "בשלמא"]) else
  false

theorem criterion (j : Prop) (f t : Nat) (q : test «rav-sheizvi» «rabbi-yehudah-b-ilai» j f t) :
    (participant «rava» = true) ∧
    ((f=2 ↔ j) ∧ (f=1 ↔ ¬j)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-sheizvi»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f t x y : Nat) (q : test «rav-sheizvi» «rabbi-yehudah-b-ilai» True f t) (k : test «rav-sheizvi» «rabbi-yehudah-b-ilai» False x y) :
    (participant «rava» = true) ∧
    (f=y ∧ t-y=f-x ∧ t=y+1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-sheizvi»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SacrificialFatCounts
