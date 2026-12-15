import VerifiedTalmud.Catalog
/-! 5a:8–9. Hold the presence on Sinai fixed and vary whether Sinai itself was lifted. The argument appeals to the mountain remaining in place. The parenthetical bush comparison repeats the choice of a humble setting. The flags denote selection for grandeur in the mountain and tree examples. -/
namespace Talmud.SinaiAndTheBushAsExamples
open Catalog

def paragraph8 : List String := ["ומסתברא", "כמ\"ד", "אני", "את", "דכא", "שהרי", "הקב\"ה", "הניח", "כל", "הרים", "וגבעות", "והשרה", "שכינתו", "על", "הר", "סיני", "ולא", "גבה", "הר", "סיני", "למעלה"]
def paragraph9 : List String := ["א\"ר", "יוסף", "לעולם", "ילמד", "אדם", "מדעת", "קונו", "שהרי", "הקב\"ה", "הניח", "כל", "הרים", "וגבעות", "והשרה", "שכינתו", "על", "הר", "סיני", "(והניח", "כל", "אילנות", "טובות", "והשרה", "שכינתו", "בסנה)"]

def words : List String := paragraph8 ++ paragraph9
abbrev withLowly (presence raised : Bool) := presence && !raised
abbrev favorsGrandeur (mountain tree : Bool) := mountain || tree

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 21).take 2 = ["א\"ר", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 10 = ["והשרה", "שכינתו", "על", "הר", "סיני", "ולא", "גבה", "הר", "סיני", "למעלה"]) ∧
    (withLowly true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 5 = ["לעולם", "ילמד", "אדם", "מדעת", "קונו"] ∧
     (words.drop 34).take 5 = ["והשרה", "שכינתו", "על", "הר", "סיני"] ∧
     (words.drop 39).take 7 = ["(והניח", "כל", "אילנות", "טובות", "והשרה", "שכינתו", "בסנה)"]) ∧
    (favorsGrandeur false false = false ∧ (∀ m t : Bool, favorsGrandeur m t = false → m = false ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,fun m t => by cases m <;> cases t <;> decide⟩

end Talmud.SinaiAndTheBushAsExamples
