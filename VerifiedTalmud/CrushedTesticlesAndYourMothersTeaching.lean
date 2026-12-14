import VerifiedTalmud.Catalog
/-! 93b:2–3. The flags mark that the tissue does not rot and that air cannot reach it. Absence of rot shows life only if air reaches the tissue. They are permitted, but he should not eat them, following the custom of his family: “forsake not the teaching of your mother.” -/
namespace Talmud.CrushedTesticlesAndYourMothersTeaching
open Catalog

def paragraph2 : List String := ["ואידך", "האי", "דלא", "קא", "מסרחן", "דלא", "קא", "שליט", "בהו", "אוירא", "ואידך", "האי", "דלא", "בריין", "כחישותא", "הוא", "דנקט", "להו"]
def paragraph3 : List String := ["א\"ל", "רבי", "יוחנן", "לרב", "שמן", "בר", "אבא", "הני", "ביעי", "חשילתא", "שריין", "ואת", "לא", "תיכול", "משום", "(משלי", "א,", "ח)", "ואל", "תטוש", "תורת", "אמך"]

def words : List String := paragraph2 ++ paragraph3
abbrev livingTissue (noRot airSealed : Bool) := noRot && !airSealed
abbrev eats (permitted familyCustom : Bool) := permitted && !familyCustom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 21).take 4 = ["לרב", "שמן", "בר", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 5).take 5 = ["דלא", "קא", "שליט", "בהו", "אוירא"]) ∧
    (livingTissue true true = false ∧ livingTissue true false = true ∧ livingTissue false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 28).take 4 = ["שריין", "ואת", "לא", "תיכול"]) ∧
    (eats true true = false ∧ eats true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrushedTesticlesAndYourMothersTeaching
