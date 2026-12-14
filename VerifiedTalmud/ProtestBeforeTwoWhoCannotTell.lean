import VerifiedTalmud.Catalog
/-! 38b:5. Flags: Rav’s view, a protest before two witnesses, witnesses able to report it. A protest outside his presence counts when the witnesses can tell him. The Gemara says this is Rav’s new teaching: even then it is a protest. -/
namespace Talmud.ProtestBeforeTwoWhoCannotTell
open Catalog

def words : List String := ["ורב", "מאי", "קמ\"ל", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "והא", "אמרה", "רב", "חדא", "זימנא", "אלא", "הא", "קמ\"ל", "דאפילו", "מיחה", "בפני", "ב'", "שאין", "יכולין", "לומר", "לו", "הויא", "מחאה"]

abbrev protestCounts (ravView beforeTwo canReport : Bool) := beforeTwo && (ravView || canReport)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["מחאה", "שלא", "בפניו", "הויא", "מחאה"]) ∧
    (protestCounts r true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 6 = ["שאין", "יכולין", "לומר", "לו", "הויא", "מחאה"]) ∧
    (protestCounts true true c = true ∧ protestCounts false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProtestBeforeTwoWhoCannotTell
