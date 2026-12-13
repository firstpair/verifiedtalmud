import VerifiedTalmud.Catalog
/-! 3b:6–8. The same four-word rationale occurs exactly twice, in the opening explanation and in Shammai’s first-person reply. The account of Hillel’s assumption falls strictly between them. The seven-word conditional appears twice in Hillel’s discussion. It is distinct from Rava’s four-word formula and is absent from Shammai’s reply. -/
namespace Talmud.RavaAndShammaiOnTheReasonHillelAssumes
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "טעמא", "דשמאי", "משום", "בטול", "פריה", "ורביה", "תניא", "נמי", "הכי", "אמר", "לו", "שמאי", "להלל", "א\"כ", "בטלת", "בנות", "ישראל", "מפריה", "ורביה"]
def paragraph7 : List String := ["ומאן", "דתני", "האי", "לישנא", "הא", "תניא", "כי", "האיך", "לישנא", "דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי", "התם", "הלל", "הוא", "דקטעי", "הוא", "סבר", "טעמא", "דשמאי", "דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי", "וקא", "מקשי", "ליה", "קופה"]
def paragraph8 : List String := ["ואמר", "ליה", "שמאי", "טעמא", "דידי", "משום", "בטול", "פריה", "ורביה", "ולמאי", "דקטעית", "נמי", "דקמקשית", "קופה", "לזו", "יש", "לה", "שולים", "ולזו", "אין", "לה", "שולים"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «shammai» then decide ((words.drop 13).take 1 = ["שמאי"]) else
  if p = «hillel» then decide ((words.drop 38).take 1 = ["הלל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 0).take 4 = ["רבא", "אמר", "טעמא", "דשמאי"] ∧
     (words.drop 37).take 4 = ["התם", "הלל", "הוא", "דקטעי"] ∧
     (words.drop 56).take 5 = ["ואמר", "ליה", "שמאי", "טעמא", "דידי"]) ∧
    (hits = [4, paragraph6.length + paragraph7.length + 5] ∧ paragraph6.length < 38 ∧ 38 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 42).take 3 = ["סבר", "טעמא", "דשמאי"] ∧
     (words.drop 30).take 7 = ["דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי"] ∧
     (words.drop 52).take 4 = ["וקא", "מקשי", "ליה", "קופה"]) ∧
    (let alt := (((words.drop 30).take 7).map letters); let countIn := fun (xs : List String) => ((List.range xs.length).filter fun i => letters (xs[i]?.getD "") == alt.headD [] && ((xs.drop i).take 7).map letters == alt).length; countIn paragraph7 = 2 ∧ countIn paragraph8 = 0 ∧ alt ≠ formula) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndShammaiOnTheReasonHillelAssumes
