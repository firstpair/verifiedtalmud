import VerifiedTalmud.Catalog
/-! 113a:10–11. The common attribution occurs twice across the adjoining lists, despite the different named transmitters. Verify the exact starts of the shared formula and distinguish the later explanation from the first attribution. -/
namespace Talmud.JerusalemAdviceTransmissions
open Catalog

def paragraph10 : List String := ["ג'", "דברים", "א\"ר", "יוחנן", "משום", "אנשי", "ירושלים", "כשאתה", "יוצא", "למלחמה", "אל", "תצא", "בראשונה", "אלא", "תצא", "באחרונה", "כדי", "שתכנס", "בראשונה", "ועשה", "שבתך", "חול", "ואל", "תצטרך", "לבריות", "והוי", "משתדל", "עם", "מי", "שהשעה", "משחקת", "לו"]
def paragraph11 : List String := ["(א\"ר)", "שלשה", "דברים", "א\"ר", "יהושע", "בן", "לוי", "משום", "אנשי", "ירושלים", "אל", "תרבה", "בגנות", "משום", "מעשה", "שהיה", "בתך", "בגרה", "שחרר", "עבדך", "ותן", "לה", "והוי", "זהיר", "באשתך", "מחתנה", "הראשון", "מ\"ט", "רב", "חסדא", "אמר", "משום", "ערוה", "רב", "כהנא", "אמר", "משום", "ממון", "הא", "והא", "איתנהו"]

def words : List String := paragraph10 ++ paragraph11
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 36).take 1 = ["יהושע"]) else
  if p = «rav-chisda» then decide ((words.drop 61).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 5 = ["א\"ר", "יוחנן", "משום", "אנשי", "ירושלים"] ∧
     (words.drop 35).take 7 = ["א\"ר", "יהושע", "בן", "לוי", "משום", "אנשי", "ירושלים"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 33).take 6 = ["שלשה", "דברים", "א\"ר", "יהושע", "בן", "לוי"] ∧
     (words.drop 60).take 3 = ["רב", "חסדא", "אמר"]) ∧
    (hits = [4, 39] ∧ 39 < 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerusalemAdviceTransmissions
