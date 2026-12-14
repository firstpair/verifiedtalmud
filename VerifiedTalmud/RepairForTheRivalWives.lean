import VerifiedTalmud.Catalog
/-! 14b:16. The flags mark levirate marriage, a release by ḥalitza, and judgement by Beit Shammai. If the rival wife is taken in levirate marriage, Beit Hillel call the child a mamzer; if she marries out without ḥalitza, Beit Shammai call the child flawed. The remedy, spelled out in the continuation, is that the rival wives perform ḥalitza and are not taken in levirate marriage. Then neither school finds a flaw in the child. -/
namespace Talmud.RepairForTheRivalWives
open Catalog

def words : List String := ["תא", "שמע", "דאמר", "רבי", "יוחנן", "בן", "נורי", "היאך", "הלכה", "זו", "רווחת", "בישראל", "נעשה", "כדברי", "ב\"ש", "הולד", "ממזר", "לדברי", "ב\"ה", "נעשה", "כדברי", "ב\"ה", "הולד", "פגום", "לדברי", "ב\"ש", "בואו", "ונתקן", "להן", "לצרות"]

abbrev childFlawed (performsYibbum didHalitza judgeIsShammai : Bool) := (performsYibbum && !judgeIsShammai) || (!performsYibbum && !didHalitza && judgeIsShammai)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 3).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 15).take 3 = ["הולד", "ממזר", "לדברי"]) ∧
    (childFlawed true h false = true ∧ childFlawed false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 26).take 4 = ["בואו", "ונתקן", "להן", "לצרות"]) ∧
    (childFlawed false true j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.RepairForTheRivalWives
