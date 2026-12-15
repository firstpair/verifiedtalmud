import VerifiedTalmud.Catalog
/-! 96a:5–6. The first tanna: one must remove all of it; Rabbi Yehuda: enough to fulfill the mitzva of removal. The function returns whether a Sage requires the whole nerve. An olive-bulk from each of the two nerves earns eighty lashes by the first tanna; Rabbi Yehuda, who holds that only one thigh’s nerve is forbidden, gives forty. -/
namespace Talmud.SciaticNerveRemovalAndLashes
open Catalog

def paragraph5 : List String := ["מתני׳", "הנוטל", "גיד", "הנשה", "צריך", "שיטול", "את", "כולו", "ר'", "יהודה", "אומר", "כדי", "לקיים", "בו", "מצות", "נטילה"]
def paragraph6 : List String := ["האוכל", "מגיד", "הנשה", "כזית", "סופג", "ארבעים", "אכלו", "ואין", "בו", "כזית", "חייב", "אכל", "מזה", "כזית", "ומזה", "כזית", "סופג", "שמונים", "ר'", "יהודה", "אומר", "אינו", "סופג", "אלא", "ארבעים:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustRemoveAll (p : Person) : Bool := !(decide (p = «rabbi-yehudah-b-ilai»))
abbrev lashes (p : Person) (olives : Nat) : Nat := if p = «rabbi-yehudah-b-ilai» then 40 * min olives 1 else 40 * olives

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 7 = ["הנוטל", "גיד", "הנשה", "צריך", "שיטול", "את", "כולו"]) ∧
    (mustRemoveAll «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 7 = ["ר'", "יהודה", "אומר", "אינו", "סופג", "אלא", "ארבעים:"]) ∧
    (lashes «rabbi-yehudah-b-ilai» 2 = 40 ∧ lashes «rabbi-yehudah-b-ilai» 1 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SciaticNerveRemovalAndLashes
