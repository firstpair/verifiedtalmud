import VerifiedTalmud.Catalog
/-! 87a:16. The three illnesses announced in the opening have three corresponding markers. The first introduces the episode involving Gehazi, and the third introduces the final illness. The first episode has the bare numeral. The other two each have its conjunction-prefixed form. The two hands named within the first clause do not introduce another illness. -/
namespace Talmud.ElishasThreeIllnesses
open Catalog

def words : List String := ["תנו", "רבנן", "שלשה", "חלאין", "חלה", "אלישע", "אחד", "שדחפו", "לגיחזי", "בשתי", "ידיו", "ואחד", "שגירה", "דובין", "בתינוקות", "ואחד", "שמת", "בו", "שנאמר", "(מלכים", "ב", "יג,", "יד)", "ואלישע", "חלה", "את", "חליו", "אשר", "ימות", "בו:"]

def clauses := (List.range words.length).filter fun i => words[i]? == some "אחד" || words[i]? == some "ואחד"

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 5).take 1 = ["אלישע"]) else
  if p = «gechazi» then decide ((words.drop 8).take 1 = ["לגיחזי"]) else
  false

theorem textualCase  :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 2).take 4 = ["שלשה", "חלאין", "חלה", "אלישע"] ∧
     (words.drop 6).take 5 = ["אחד", "שדחפו", "לגיחזי", "בשתי", "ידיו"] ∧
     (words.drop 15).take 3 = ["ואחד", "שמת", "בו"]) ∧
    (clauses.length = 3 ∧ words.idxOf "לגיחזי" < words.idxOf "ואחד" ∧ words.idxOf "שמת" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 6).take 5 = ["אחד", "שדחפו", "לגיחזי", "בשתי", "ידיו"] ∧
     (words.drop 11).take 7 = ["ואחד", "שגירה", "דובין", "בתינוקות", "ואחד", "שמת", "בו"]) ∧
    (words.count "אחד" = 1 ∧ words.count "ואחד" = 2 ∧ words.idxOf "בשתי" < words.idxOf "ואחד") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElishasThreeIllnesses
