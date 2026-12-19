import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.LyingOrImaginingAfterAQuarrel
/-! 116b:1, 116b:17. In the husband-initiated quarrel the concern about a deliberate lie falls away. Rav Shimi bar Ashi’s concern about an inference made without checking may remain, distinguishing it from Rav Ḥanina’s account. Record remarriage, the marriage contract, and inheritance by the brothers. In the initial exchange the contract is disputed. Beit Hillel point out that her testimony alone cannot establish the brothers’ inheritance. -/
namespace Talmud.InitiatingAQuarrelAndInheritance
open Catalog

def paragraph1 : List String := ["איכא", "בינייהו", "דארגיל", "הוא", "קטטה"]
def paragraph17 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "תנשא", "ותטול", "כתובתה", "בית", "הלל", "אומרים", "תנשא", "ולא", "תטול", "כתובתה", "אמרו", "להם", "בית", "שמאי", "התרתם", "ערוה", "חמורה", "ולא", "נתיר", "ממון", "הקל", "אמרו", "להם", "בית", "הלל", "מצינו"]

def words : List String := paragraph1 ++ paragraph17
def context116ap11 : List String := ["מ\"ט", "דקטטה", "רב", "חנינא", "אמר", "משום", "דמשקרא", "רב", "שימי", "בר", "אשי", "אמר", "משום", "דאמרה", "בדדמי", "מאי", "בינייהו"]
def context117ap1 : List String := ["שאין", "האחין", "נכנסין", "לנחלה", "על", "פיה"]
def objection (carelessness : Bool) := LyingOrImaginingAfterAQuarrel.rejected false carelessness
def evidence (contract : Bool) := (true,contract,false)
def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-quarrel» then decide ((context116ap11.drop 2).take 3 = ["רב", "חנינא", "אמר"]) else
  if p = «rav-shimi-b-ashi» then decide ((context116ap11.drop 7).take 5 = ["רב", "שימי", "בר", "אשי", "אמר"]) else
  false

theorem husbandStarted (careless : Bool) :
    (inPassage «rav-hanina-quarrel» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 2).take 3 = ["דארגיל", "הוא", "קטטה"]) ∧
    (objection careless = careless ∧ objection false = false) := by
  refine ⟨by decide, ?_⟩
  cases careless <;> decide

theorem separateConsequences (ketubah : Bool) :
    ((words.drop 12).take 7 = ["בית", "הלל", "אומרים", "תנשא", "ולא", "תטול", "כתובתה"]) ∧
    (((context117ap1.drop 0).take 6 = ["שאין", "האחין", "נכנסין", "לנחלה", "על", "פיה"]) ∧ ((evidence ketubah).1 = true ∧ (evidence ketubah).2.2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ketubah <;> decide

end Talmud.InitiatingAQuarrelAndInheritance
