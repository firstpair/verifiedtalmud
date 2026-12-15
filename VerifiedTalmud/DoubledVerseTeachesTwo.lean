import VerifiedTalmud.Catalog
/-! 17b:2–3. The first flag marks the improper intention, the second that it concerns an olive-bulk. Like eating, intention to burn renders piggul only for an olive-bulk. He answers that the verse could have repeated a single form; the mixed doubled form teaches two things. ר"א is read as Rabbi Eliezer, the Tanna of the mishna on 17a whom the English names, taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.DoubledVerseTeachesTwo
open Catalog

def paragraph2 : List String := ["א\"נ", "מה", "אכילה", "בכזית", "אף", "הקטרה", "בכזית", "ולעולם", "אכילה", "דאורחא", "משמע"]
def paragraph3 : List String := ["ור\"א", "א\"כ", "לכתוב", "רחמנא", "אם", "האכל", "האכל", "א\"נ", "אם", "יאכל", "יאכל", "מאי", "האכל", "יאכל", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph2 ++ paragraph3
abbrev lessons (doubled : Bool) : Nat := if doubled then 2 else 1
abbrev renderPiggul (intention oliveBulk : Bool) : Bool := intention && oliveBulk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["ור\"א", "א\"כ"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["מה", "אכילה", "בכזית", "אף", "הקטרה", "בכזית"]) ∧
    (renderPiggul i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 6 = ["מאי", "האכל", "יאכל", "שמעת", "מינה", "תרתי"]) ∧
    (lessons true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubledVerseTeachesTwo
