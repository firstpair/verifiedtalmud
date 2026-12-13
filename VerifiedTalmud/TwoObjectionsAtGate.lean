import VerifiedTalmud.Catalog
/-! 56a:17. The exit with Rabbi Eliezer and Rabbi Yehoshua requires abandoning both proposed acts in the narrative model. Dropping one leaves the other objection intact. Removing the second proposed action changes the outcome precisely if it was still contemplated and the first had already been rejected. -/
namespace Talmud.TwoObjectionsAtGate
open Catalog

def words : List String := ["עביד", "הכי", "נכנס", "בו", "רבי", "אליעזר", "מצד", "אחד", "ורבי", "יהושע", "מצד", "אחר", "כי", "מטו", "לפיתחא", "בעו", "למדקריה", "אמר", "להו", "יאמרו", "רבן", "דקרו", "בעו", "למדחפיה", "אמר", "להו", "יאמרו", "רבן", "דחפו", "פתחו", "ליה", "בבא", "נפק"]

def pass (threaten push : Bool) := !threaten && !push

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 10 = ["נכנס", "בו", "רבי", "אליעזר", "מצד", "אחד", "ורבי", "יהושע", "מצד", "אחר"] ∧
     (words.drop 19).take 3 = ["יאמרו", "רבן", "דקרו"] ∧
     (words.drop 26).take 3 = ["יאמרו", "רבן", "דחפו"]) ∧
    (pass a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 3 = ["יאמרו", "רבן", "דקרו"] ∧
     (words.drop 26).take 7 = ["יאמרו", "רבן", "דחפו", "פתחו", "ליה", "בבא", "נפק"]) ∧
    (pass a b ≠ pass a false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoObjectionsAtGate
