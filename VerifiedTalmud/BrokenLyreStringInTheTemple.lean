import VerifiedTalmud.Catalog
/-! 103a:2–3. View 0 is the first tanna, 1 Rabbi Shimon, 2 Rabbi Shimon ben Elazar. Method 1 is tying, 2 looping, 3 winding the string. The first tanna ties; Rabbi Shimon loops. Even a loop spoils the sound, so he lets the string down from below and winds it at the top, or the reverse. -/
namespace Talmud.BrokenLyreStringInTheTemple
open Catalog

def paragraph2 : List String := ["אלא", "לא", "קשיא", "הא", "ר\"ש", "הא", "רבנן", "דתניא", "בן", "לוי", "שנפסקה", "לו", "נימא", "בכנור", "קושרה", "ר'", "שמעון", "אומר", "עונבה"]
def paragraph3 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "אף", "היא", "אינה", "משמעת", "את", "הקול", "אלא", "משלשל", "מלמטה", "וכורך", "מלמעלה", "או", "משלשל", "מלמעלה", "וכורך", "מלמטה"]

def words : List String := paragraph2 ++ paragraph3
abbrev repairAllowed (view method : Nat) : Bool := method == view + 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 4 = ["ר'", "שמעון", "אומר", "עונבה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 19).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 8).take 7 = ["בן", "לוי", "שנפסקה", "לו", "נימא", "בכנור", "קושרה"]) ∧
    (repairAllowed 0 1 = true ∧ repairAllowed 1 2 = true ∧ repairAllowed 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 30).take 5 = ["אלא", "משלשל", "מלמטה", "וכורך", "מלמעלה"]) ∧
    (repairAllowed 2 3 = true ∧ repairAllowed 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrokenLyreStringInTheTemple
