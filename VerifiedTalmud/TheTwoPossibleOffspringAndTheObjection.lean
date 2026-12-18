import VerifiedTalmud.Catalog
/-! 27a:1. At 26b:12–13 Rabbi Yosei ben Shaul asks Rabbi Yehuda HaNasi about attachment. The baraita treats attachment as a possible case and then withholds concern for a second offspring. An admitted case without concern therefore refutes a universal denial of attachment. For the unattached case represent two possible classifications by opposite Boolean values. The pair of flags records whether each classification occurs in that hypothetical pair. -/
namespace Talmud.TheTwoPossibleOffspringAndTheObjection
open Catalog

def words : List String := ["חומר", "שני", "ולדות", "שאני", "אומר", "שמא", "נמוח", "שפיר", "של", "שליא", "ונמוח", "שליא", "של", "שפיר", "תיובתא"]

abbrev concern1693 (tied : Bool) := !tied
abbrev covered1693 (first second : Bool) := (first || second, !first || !second)
def inPassage (p : Person) : Bool := [«rebbi-yossi-b-shaul»,«rabi»].contains p

theorem textualCase (admitted : Bool → Prop) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["חומר", "שני", "ולדות"] ∧
     (words.drop 14).take 1 = ["תיובתא"]) ∧
    ((∃ t, admitted t ∧ concern1693 t = false) ↔ ¬(∀ t, admitted t → t = false)) := by
  refine ⟨by decide, ?_⟩
  simp [concern1693, Bool.forall_bool]

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 9 = ["שמא", "נמוח", "שפיר", "של", "שליא", "ונמוח", "שליא", "של", "שפיר"]) ∧
    (covered1693 a b = (true,true) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTwoPossibleOffspringAndTheObjection
