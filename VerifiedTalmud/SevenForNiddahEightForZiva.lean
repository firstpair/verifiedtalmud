import VerifiedTalmud.Catalog
/-! 69b:1–2. Eight and seven. Eight for ziva. -/
namespace Talmud.SevenForNiddahEightForZiva
open Catalog

def paragraph1 : List String := ["ותמני", "לזיבה", "אתאי", "קמן", "בלילותא", "יהבינן", "לה", "תמני", "לנדה", "ושב", "לזיבה"]
def paragraph2 : List String := ["זיבה", "תמני", "בעיא", "אלא", "אידי", "ואידי", "שב", "לנדה", "ותמני", "לזיבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev ziva3949 : Nat := 8

theorem textualCase  :
    ((words.drop 5).take 6 = ["יהבינן", "לה", "תמני", "לנדה", "ושב", "לזיבה"]) ∧
    (ziva3949 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["אלא", "אידי", "ואידי", "שב", "לנדה", "ותמני", "לזיבה"]) ∧
    (ziva3949 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenForNiddahEightForZiva
