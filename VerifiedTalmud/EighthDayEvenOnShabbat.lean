import VerifiedTalmud.Catalog
/-! 132a:19–21. The number is the day of the child’s life. Only the eighth day overrides Shabbat; an earlier or a delayed circumcision does not. The flags mark the need to exclude a day before the eighth and a day after it. Both are needed, so two words would be required, and the Gemara returns to Rabbi Yoḥanan. -/
namespace Talmud.EighthDayEvenOnShabbat
open Catalog

def paragraph19 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "אמר", "קרא", "שמיני", "שמיני", "אפילו", "בשבת"]
def paragraph20 : List String := ["האי", "שמיני", "מיבעי", "ליה", "למעוטי", "שביעי", "שביעי", "מבן", "שמנת", "ימים", "נפקא"]
def paragraph21 : List String := ["ואכתי", "מיבעי", "ליה", "חד", "למעוטי", "שביעי", "וחד", "למעוטי", "תשיעי", "דאי", "מחד", "הוה", "אמינא", "שביעי", "הוא", "דלא", "מטא", "זמניה", "אבל", "משמיני", "ואילך", "זמניה", "הוא", "אלא", "מחוורתא", "כדרבי", "יוחנן"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev overridesShabbat (day : Nat) : Bool := day == 8
abbrev exclusionsNeeded (before after : Bool) : Nat := (if before then 1 else 0) + (if after then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 3 = ["מחוורתא", "כדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["שמיני", "שמיני", "אפילו", "בשבת"]) ∧
    (overridesShabbat 8 = true ∧ overridesShabbat 7 = false ∧ overridesShabbat 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["חד", "למעוטי", "שביעי", "וחד", "למעוטי", "תשיעי"]) ∧
    (exclusionsNeeded true true = 2 ∧ exclusionsNeeded true false = 1 ∧ exclusionsNeeded b a = exclusionsNeeded a b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EighthDayEvenOnShabbat
