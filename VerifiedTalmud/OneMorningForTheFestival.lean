import VerifiedTalmud.Catalog
/-! 97a:2. Count days from the beginning of the Festival. The departure morning is reached by adding the remaining stay to an elapsed day. The explanation offered for Rabbi Tarfon gives all days within the same stay a common endpoint. -/
namespace Talmud.OneMorningForTheFestival
open Catalog

def words : List String := ["גמ׳", "מאי", "טעמא", "דר\"ט", "דאמר", "קרא", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהלך", "הכתוב", "עשאו", "לכולן", "בקר", "אחד"]

abbrev departure158 (stay day : Nat) := day + (stay - day)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 3).take 1 = ["דר\"ט"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 9).take 4 = ["ופנית", "בבקר", "והלכת", "לאהלך"]) ∧
    (d ≤ s → departure158 s d = s) := by
  refine ⟨by decide, ?_⟩
  unfold departure158
  omega

theorem consequence (a b s : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 13).take 5 = ["הכתוב", "עשאו", "לכולן", "בקר", "אחד"]) ∧
    (a ≤ s → b ≤ s → departure158 s a = departure158 s b) := by
  refine ⟨by decide, ?_⟩
  unfold departure158
  omega

end Talmud.OneMorningForTheFestival
