import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 31b:4–11. Resale does not restart the year. The
buyer who takes permanently at expiry is disputed independently.
Rabbi Abba bar Memel compares sales on Adar I 15 and Adar II 1
and makes the same comparison for births of lambs.
MODELING: Whole dates at a common time of day. The following year
has one Adar. Use dates existing in all three months. Parameterize
the first month's length and the start of the next Adar rather than
assuming a fixed lunar year. Keep Rabbi's 365-day view separate.
-/

namespace Talmud.AdarDates
open Catalog

def vest (sage : Person) (original saleAgain period now holder : Nat) :=
  original < saleAgain ∧ saleAgain < original+period ∧ original+period ≤ now ∧
    ((sage = «rabbi-elazar-b-pedat» ∧ holder = 1) ∨
     (sage = «rabbi-yochanan-b-napacha» ∧ holder = 2))

def attribution5 : List String := ["למי", "חלוט", "רבי", "אלעזר", "אומר", "לראשון", "חלוט", "רבי", "יוחנן", "אמר", "לשני", "חלוט", "בשלמא", "לר'", "אלעזר", "דלדידיה", "קא", "מנינן", "אלא", "לרבי", "יוחנן", "מאי", "טעמא", "אמר", "רבי", "אבא", "בר", "ממל", "מה", "מכר", "לו", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו"]
def attribution9 : List String := ["מתקיף", "לה", "רבינא", "ולימא", "ליה", "אנא", "קדים", "אכיל", "ירוקא", "מקמא", "דידך", "משום", "דאמר", "ליה", "את", "נחיתת", "לעיבורא", "אנא", "לא", "נחיתנא", "לעיבורא"]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution5.drop 24).take 4 = ["רבי", "אבא", "בר", "ממל"]) else
  if p = «ravina-unspecified» then decide ((attribution9.drop 2).take 1 = ["רבינא"]) else
  false

theorem same_expiry (a b p n : Nat) :
    (participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    (vest «rabbi-elazar-b-pedat» a b p n 1 ↔ vest «rabbi-yochanan-b-napacha» a b p n 2) := by
  refine ⟨by decide, ?_⟩
  simp [vest]

theorem resale_error (a b p n : Nat) (ha : a < b) (hb : b < a+p) :
    (vest «rabbi-yochanan-b-napacha» a b p n 2 ∧ n < b+p) ↔
      ∃ elapsed : Nat, elapsed < b-a ∧ n = a+p+elapsed := by
  simp [vest, ha, hb]
  constructor
  · intro h
    exact ⟨n-(a+p),by omega⟩
  · rintro ⟨_,h⟩
    omega

def anniversary (sage : Person) (next day endpoint : Nat) :=
  sage = «rebbi-abba-b-rebbi-mamal» ∧ endpoint = next + day

def solar (sage : Person) (date endpoint : Nat) :=
  sage = «rabi» ∧ endpoint = date + 365

theorem reversed_order (length next x y ex ey : Nat)
    (hx : x ≤ length) (hy : 0 < y)
    (a : anniversary «rebbi-abba-b-rebbi-mamal» next x ex)
    (b : anniversary «rebbi-abba-b-rebbi-mamal» next y ey) :
    (x < length+y ∧ ey < ex) ↔ y < x := by
  unfold anniversary at a b
  omega

theorem elapsed_difference (length next x y ex ey : Nat) (hn : length ≤ next)
    (a : anniversary «rebbi-abba-b-rebbi-mamal» next x ex)
    (b : anniversary «rebbi-abba-b-rebbi-mamal» next y ey) :
    (participant «ravina-unspecified» = true) ∧
    (ex-x = ey-(length+y) + length) := by
  refine ⟨by decide, ?_⟩
  unfold anniversary at a b
  omega

theorem witness_window (next ex ey now : Nat)
    (a : anniversary «rebbi-abba-b-rebbi-mamal» next 15 ex)
    (b : anniversary «rebbi-abba-b-rebbi-mamal» next 1 ey) :
    (ey ≤ now ∧ now < ex) ↔ ∃ d : Nat, 1 ≤ d ∧ d ≤ 14 ∧ now = next+d := by
  unfold anniversary at a b
  constructor
  · intro h
    exact ⟨now-next,by omega⟩
  · rintro ⟨_,h⟩
    omega

theorem fixed_year_preserves_order (x y ex ey : Nat)
    (a : solar «rabi» x ex) (b : solar «rabi» y ey) :
    (x < y ↔ ex < ey) ∧ ey-ex = y-x := by
  unfold solar at a b
  omega

theorem cannot_agree_on_both (length next x y : Nat) (hl : 0 < length) :
    ¬ ∃ a b, anniversary «rebbi-abba-b-rebbi-mamal» next x a ∧
      anniversary «rebbi-abba-b-rebbi-mamal» next y b ∧
      solar «rabi» x a ∧ solar «rabi» (length+y) b := by
  simp only [anniversary, solar, eq_self, true_and]
  rintro ⟨_,_,h⟩
  omega

theorem bracketing (length next x y a b c d : Nat)
    (f : anniversary «rebbi-abba-b-rebbi-mamal» next x a)
    (s : anniversary «rebbi-abba-b-rebbi-mamal» next y b)
    (u : solar «rabi» x c) (v : solar «rabi» (length+y) d) :
    (c < a ∧ b < d) ↔ 365 < next ∧ next < 365+length := by
  unfold anniversary at f s
  unfold solar at u v
  omega

end Talmud.AdarDates
