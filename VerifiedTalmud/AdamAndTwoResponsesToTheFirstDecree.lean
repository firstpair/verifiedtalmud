import VerifiedTalmud.Catalog
/-! 118a:8–9. Order the first narrator, the subject and the subsequent commentator. Use continued eating of field plants as the counterexample offered by Reish Lakish. -/
namespace Talmud.AdamAndTwoResponsesToTheFirstDecree
open Catalog

def paragraph8 : List String := ["א\"ר", "יהושע", "בן", "לוי", "בשעה", "שאמר", "הקב\"ה", "לאדם", "(בראשית", "ג,", "יח)", "וקוץ", "ודרדר", "תצמיח", "לך", "זלגו", "עיניו", "דמעות", "אמר", "לפניו", "רבש\"ע", "אני", "וחמורי", "נאכל", "באבוס", "אחד", "כיון", "שאמר", "לו", "(בראשית", "ג,", "יט)", "בזעת", "אפך", "תאכל", "לחם", "נתקררה", "דעתו"]
def paragraph9 : List String := ["אמר", "ר\"ש", "בן", "לקיש", "אשרינו", "אם", "עמדנו", "בראשונה", "ועדיין", "לא", "פלטינן", "מינה", "דקא", "אכלינן", "עיסבי", "דדברא"]

def words : List String := paragraph8 ++ paragraph9
abbrev roles := [«rabbi-yehoshua-b-levi»,«adam»,«rabbi-shimon-b-lakish»]
abbrev entirelyEscaped (herbs bread : Bool) := bread && !herbs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «adam» then decide ((words.drop 7).take 1 = ["לאדם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «adam» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "לוי"] ∧
     (words.drop 7).take 1 = ["לאדם"] ∧
     (words.drop 32).take 6 = ["בזעת", "אפך", "תאכל", "לחם", "נתקררה", "דעתו"] ∧
     (words.drop 38).take 4 = ["אמר", "ר\"ש", "בן", "לקיש"]) ∧
    (roles.take 2 = [«rabbi-yehoshua-b-levi»,«adam»] ∧ roles.getLast? = some «rabbi-shimon-b-lakish» ∧ «rabbi-yehoshua-b-levi» ≠ «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «adam» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 46).take 8 = ["ועדיין", "לא", "פלטינן", "מינה", "דקא", "אכלינן", "עיסבי", "דדברא"]) ∧
    (entirelyEscaped h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AdamAndTwoResponsesToTheFirstDecree
