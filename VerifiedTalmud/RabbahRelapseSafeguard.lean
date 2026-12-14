import VerifiedTalmud.Catalog
/-! 16b:8–10. On Rabbah’s account all require writing for the intended recipient. Model the extra precaution as remaining after instruction only for the side that fears relapse. Hold the position on the decree fixed before and after instruction. -/
namespace Talmud.RabbahRelapseSafeguard
open Catalog

def paragraph8 : List String := ["לימא", "דרבה", "ורבא", "תנאי", "היא", "לא", "רבא", "מתרץ", "כלישנא", "קמא"]
def paragraph9 : List String := ["ורבה", "אמר", "לך", "דכולי", "עלמא", "בעינן", "לשמה", "והכא", "במאי", "עסקינן", "לאחר", "שלמדו"]
def paragraph10 : List String := ["ובגזירה", "שמא", "יחזור", "הדבר", "לקלקולו", "קמיפלגי", "דמר", "סבר", "גזרינן", "ומר", "סבר", "לא", "גזרינן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev requireSafeguard (learned decree : Bool) := !learned || decree

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["דרבה"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["ורבא"]) else
  false

theorem textualCase (learned : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["ורבה", "אמר", "לך", "דכולי", "עלמא", "בעינן", "לשמה"] ∧
     (words.drop 20).take 2 = ["לאחר", "שלמדו"]) ∧
    (requireSafeguard learned true ≠ requireSafeguard learned false ↔ learned = true) := by
  refine ⟨by decide, ?_⟩
  cases learned <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["דמר", "סבר", "גזרינן", "ומר", "סבר", "לא", "גזרינן"]) ∧
    (requireSafeguard false d ≠ requireSafeguard true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbahRelapseSafeguard
