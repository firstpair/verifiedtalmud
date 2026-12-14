import VerifiedTalmud.Catalog
/-! 103a:7–9. The first flag selects Rabbi Eliezer’s view, the second says the act is done for the offering. The first Tanna says it does not override Shabbat; Rabbi Eliezer says it does. The first flag selects the resolution by hand versus tool, the second says the wart is removed by hand, the third that it is dry. One permits removal by hand and forbids a tool; the other speaks of removal by hand throughout and permits a dry wart but not a moist one. -/
namespace Talmud.CuttingAWartInTheTemple
open Catalog

def paragraph7 : List String := ["גמ׳", "ורמינהו", "הרכיבו", "והבאתו", "מחוץ", "לתחום", "וחתיכת", "יבלתו", "אין", "דוחין", "רבי", "אליעזר", "אומר", "דוחין"]
def paragraph8 : List String := ["רבי", "אלעזר", "ורבי", "יוסי)", "(בן)", "חנינא", "חד", "אמר", "הא", "והא", "בלחה", "ולא", "קשיא", "כאן", "ביד", "כאן", "בכלי"]
def paragraph9 : List String := ["וחד", "אמר", "הא", "והא", "ביד", "ולא", "קשיא", "הא", "בלחה", "הא", "ביבישה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev overridesShabbat (eliezerView forOffering : Bool) := eliezerView && forOffering
abbrev wartPermitted (toolResolution byHand dry : Bool) := if toolResolution then byHand else dry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 4 = ["רבי", "אליעזר", "אומר", "דוחין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 3 = ["רבי", "אלעזר", "ורבי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 17).take 3 = ["יוסי)", "(בן)", "חנינא"]) else
  false

theorem textualCase (e o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 4 = ["רבי", "אליעזר", "אומר", "דוחין"]) ∧
    (overridesShabbat e o = true ↔ e = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem consequence (t h d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 33).take 9 = ["הא", "והא", "ביד", "ולא", "קשיא", "הא", "בלחה", "הא", "ביבישה"]) ∧
    (wartPermitted t h d = true ↔ (t = true ∧ h = true) ∨ (t = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> cases d <;> decide

end Talmud.CuttingAWartInTheTemple
