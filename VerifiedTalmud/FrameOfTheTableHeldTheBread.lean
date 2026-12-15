import VerifiedTalmud.Catalog
/-! 96b:3–4. The first flag marks the frame standing above, the second panels. Rabbi Yosei says there were no panels; the frame held the bread. The first flag marks a frame below the surface, the second a flat board that can be turned over; such a board is impure. -/
namespace Talmud.FrameOfTheTableHeldTheBread
open Catalog

def paragraph3 : List String := ["כדתניא", "ר'", "יוסי", "אומר", "לא", "היה", "שם", "סניפין", "אלא", "מסגרתו", "של", "שלחן", "מעמדת", "את", "הלחם", "אמרו", "לו", "מסגרתו", "למטה", "היתה"]
def paragraph4 : List String := ["אמר", "ר'", "יוחנן", "לדברי", "האומר", "מסגרתו", "למטה", "היתה", "טבלא", "המתהפכת", "טמאה"]

def words : List String := paragraph3 ++ paragraph4
abbrev breadHeld (frameAbove panels : Bool) : Bool := frameAbove || panels
abbrev impure (frameBelow flatBoard : Bool) : Bool := frameBelow && flatBoard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 11 = ["לא", "היה", "שם", "סניפין", "אלא", "מסגרתו", "של", "שלחן", "מעמדת", "את", "הלחם"]) ∧
    (breadHeld true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 3 = ["טבלא", "המתהפכת", "טמאה"]) ∧
    (impure true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FrameOfTheTableHeldTheBread
