import VerifiedTalmud.Catalog
/-! 113b:13–15. It does not reach three generations. Rabbi Yoḥanan derives the same name from the dead of the flood, who were shaken out there. Likeness 1 is the flesh of his ancestors, as Rabbi Ami says and a baraita teaches; likeness 2, from “some say,” is repugnant creatures. -/
namespace Talmud.ShinarShakesOffItsRich
open Catalog

def paragraph13 : List String := ["ולר\"ש", "[בן", "לקיש]", "נהי", "נמי", "דירד", "מבול", "לא\"י", "והא", "לא", "פש", "דאמר", "ר\"ל", "למה", "נקרא", "שמה", "מצולה", "שכל", "מתי", "מבול", "נצתללו", "שם", "ורבי", "יוחנן", "אמר", "למה", "נקרא", "שמה", "שנער", "שכל", "מתי", "מבול", "ננערו", "שם", "אי", "אפשר", "דלא", "אידבקו"]
def paragraph14 : List String := ["א\"ר", "אבהו", "למה", "נקרא", "שמה", "שנער", "שמנערת", "עשיריה", "והא", "קחזינן", "דהוו", "תלתא", "דרי", "לא", "משכי"]
def paragraph15 : List String := ["א\"ר", "אמי", "כל", "האוכל", "מעפרה", "של", "בבל", "כאילו", "אוכל", "בשר", "אבותיו", "תנ\"ה", "כל", "האוכל", "מעפרה", "של", "בבל", "כאילו", "אוכל", "בשר", "אבותיו", "וי\"א", "כאילו", "אוכל", "שקצים", "ורמשים:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev wealthLasts (generations : Nat) : Bool := generations < 3
abbrev likeness (eatsDust someSay : Bool) : Nat := if !eatsDust then 0 else if someSay then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 5 = ["ורבי", "יוחנן", "אמר", "למה", "נקרא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 39).take 3 = ["אבהו", "למה", "נקרא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 54).take 3 = ["אמי", "כל", "האוכל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 40).take 6 = ["למה", "נקרא", "שמה", "שנער", "שמנערת", "עשיריה"]) ∧
    (wealthLasts 2 = true ∧ wealthLasts 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 55).take 9 = ["כל", "האוכל", "מעפרה", "של", "בבל", "כאילו", "אוכל", "בשר", "אבותיו"]) ∧
    (likeness true false = 1 ∧ likeness true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShinarShakesOffItsRich
