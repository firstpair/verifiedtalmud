import VerifiedTalmud.Catalog
/-! 137a:13–14. He compares it to idolatry: whoever does a forbidden act is liable, whatever his intent. ר"א opposite Rabbi Yehoshua in this mishna is Rabbi Eliezer ben Hyrcanus. In idolatry one is not occupied with a mitzva; here he was, so he is exempt. -/
namespace Talmud.BusyWithMitzvahCircumcision
open Catalog

def paragraph13 : List String := ["ושניהם", "לא", "למדוה", "אלא", "מעבודת", "כוכבים", "ר\"א", "סבר", "כעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "אמר", "רחמנא", "לא", "תעביד", "וכי", "עביד", "מיחייב", "ה\"נ", "לא", "שנא"]
def paragraph14 : List String := ["ור'", "יהושע", "התם", "לא", "טריד", "מצוה", "הכא", "טריד", "מצוה"]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (eliezerView busyWithMitzvah : Bool) : Bool := eliezerView || !busyWithMitzvah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 2 = ["ור'", "יהושע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 10 = ["מה", "עבודת", "כוכבים", "אמר", "רחמנא", "לא", "תעביד", "וכי", "עביד", "מיחייב"]) ∧
    (liable true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 7 = ["התם", "לא", "טריד", "מצוה", "הכא", "טריד", "מצוה"]) ∧
    (liable false true = false ∧ liable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BusyWithMitzvahCircumcision
