import VerifiedTalmud.Catalog
/-! 7b:14. Use the other party’s arrival as the threshold for hearing and presenting the case. Equality is not counted as before. Allow preparation of the judge by the litigant to precede formal hearing. -/
namespace Talmud.HaninaPriorHearing
open Catalog

def words : List String := ["(דברים", "א,", "טז)", "ואצוה", "את", "שופטיכם", "בעת", "ההיא", "אמר", "רבי", "יוחנן", "כנגד", "מקל", "ורצועה", "תהא", "זריז", "(דברים", "א,", "טז)", "שמוע", "בין", "אחיכם", "ושפטתם", "אמר", "רבי", "חנינא", "אזהרה", "לבית", "דין", "שלא", "ישמע", "דברי", "בעל", "דין", "קודם", "שיבא", "בעל", "דין", "חבירו", "ואזהרה", "לבעל", "דין", "שלא", "יטעים", "דבריו", "לדיין", "קודם", "שיבא", "בעל", "דין", "חבירו", "קרי", "ביה", "נמי", "שמע", "בין", "אחיכם"]

abbrev compliant (arrival hearing presentation : Nat) := arrival ≤ hearing ∧ arrival ≤ presentation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 25).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a h p : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 5 = ["אזהרה", "לבית", "דין", "שלא", "ישמע"] ∧
     (words.drop 39).take 5 = ["ואזהרה", "לבעל", "דין", "שלא", "יטעים"]) ∧
    (compliant a h p ↔ a ≤ min h p) := by
  refine ⟨by decide, ?_⟩
  unfold compliant
  omega

theorem consequence (a h p : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 5 = ["קודם", "שיבא", "בעל", "דין", "חבירו"] ∧
     (words.drop 54).take 3 = ["שמע", "בין", "אחיכם"]) ∧
    ((a ≤ h ∧ ¬ compliant a h p) ↔ p < a ∧ a ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold compliant
  omega

end Talmud.HaninaPriorHearing
