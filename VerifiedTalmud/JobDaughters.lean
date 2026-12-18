import VerifiedTalmud.CatalogAdditions
/-! Bava Batra 16b:6–8. Read the three names and ordinal positions
in the reply to Resh Lakish. Rabbi Yoḥanan locates doubling in beauty,
not number. Model only the numerical part of the exchange. -/
namespace Talmud.JobDaughters
open Catalog

def names : List String := ["ויקרא", "שם", "האחת", "ימימה", "ושם", "השנית", "קציעה", "ושם", "השלישית", "קרן", "הפוך"]

def daughters := [«jemima»,«keziah»,«keren-happuch»]
def family (p : Person) (i : Nat) (d : Person) := p = «job-of-uz» ∧ daughters[i]? = some d
def source16b6 : List String := ["(בראשית", "ו,", "א)", "ויהי", "כי", "החל", "האדם", "לרוב", "על", "פני", "האדמה", "ובנות", "יולדו", "להם", "רבי", "יוחנן", "אמר", "רביה", "באה", "לעולם", "ריש", "לקיש", "אמר", "מריבה", "באה", "לעולם", "אמר", "ליה", "ריש", "לקיש", "לרבי", "יוחנן", "לדידך", "דאמרת", "רבייה", "באה", "לעולם", "מפני", "מה", "לא", "נכפלו", "בנותיו", "של", "איוב"]
def source16b7 : List String := ["אמר", "לו", "נהי", "דלא", "נכפלו", "בשמות", "אבל", "נכפלו", "ביופי", "דכתיב", "(איוב", "מב,", "יג)", "ויהי", "לו", "שבענה", "בנים", "ושלוש", "בנות", "ויקרא", "שם", "האחת", "ימימה", "ושם", "השנית", "קציעה", "ושם", "השלישית", "קרן", "הפוך"]
def evidencecount (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((source16b6.drop 14).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((source16b6.drop 20).take 3 = ["ריש", "לקיש", "אמר"]) else
  if p = «job-of-uz» then decide ((source16b6.drop 43).take 1 = ["איוב"]) else
  if p = «jemima» then decide ((source16b7.drop 22).take 1 = ["ימימה"]) else
  if p = «keziah» then decide ((source16b7.drop 25).take 1 = ["קציעה"]) else
  if p = «keren-happuch» then decide ((source16b7.drop 28).take 2 = ["קרן", "הפוך"]) else
  false

def source16b8 : List String := ["ימימה", "שהיתה", "דומה", "ליום", "קציעה", "שהיה", "ריחה", "נודף", "כקציעה", "קרן", "הפוך", "אמרי", "דבי", "רבי", "שילא", "שדומה", "לקרנא", "דקרש", "מחייכו", "עלה", "במערבא", "קרנא", "דקרש", "לקותא", "היא", "אלא", "אמר", "רב", "חסדא", "ככורכמא", "דרישקא", "במיניה", "שנאמר", "(ירמיהו", "ד,", "ל)", "כי", "תקרעי", "בפוך"]
def evidenceends (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((source16b8.drop 13).take 2 = ["רבי", "שילא"]) else
  if p = «rav-chisda» then decide ((source16b8.drop 27).take 2 = ["רב", "חסדא"]) else
  if p = «jeremiah» then decide ((source16b8.drop 33).take 1 = ["(ירמיהו"]) else
  false

theorem count : (evidencecount «rabbi-yochanan-b-napacha» = true ∧ evidencecount «rabbi-shimon-b-lakish» = true ∧ evidencecount «job-of-uz» = true ∧ evidencecount «jemima» = true ∧ evidencecount «keziah» = true ∧ evidencecount «keren-happuch» = true) ∧
    (daughters.Nodup ∧ daughters.length = 3 ∧ daughters.length ≠ 2*3) := by
  refine ⟨by decide, ?_⟩
  decide
theorem middle (p : Person) : family «job-of-uz» 1 p ↔ p = «keziah» := by
  simp [family,daughters,eq_comm]
theorem ends : (evidenceends «rabbi-sheila» = true ∧ evidenceends «rav-chisda» = true ∧ evidenceends «jeremiah» = true) ∧
    (family «job-of-uz» 0 «jemima» ∧ family «job-of-uz» 2 «keren-happuch» ∧ «jemima» ≠ «keren-happuch») := by
  refine ⟨by decide, ?_⟩
  unfold family
  decide
theorem noFourth (n : Nat) (p : Person) (h : family «job-of-uz» n p) : n < 3 := by
  have a := List.getElem?_eq_some_iff.mp h.2
  obtain ⟨b,_⟩ := a
  simpa [daughters] using b

end Talmud.JobDaughters
