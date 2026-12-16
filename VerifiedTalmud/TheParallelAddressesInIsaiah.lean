import VerifiedTalmud.Catalog
/-! 17a:13. The exposition compares the promises. The citation first addresses women at ease and calls on them to hear the speaker’s voice. The second group is addressed as confident daughters. Its four words follow the first five and end with the parallel appeal to listen. -/
namespace Talmud.TheParallelAddressesInIsaiah
open Catalog

def words : List String := ["גדולה", "הבטחה", "שהבטיחן", "הקב\"ה", "לנשים", "יותר", "מן", "האנשים", "שנא'", "(ישעיהו", "לב,", "ט)", "נשים", "שאננות", "קומנה", "שמענה", "קולי", "בנות", "בוטחות", "האזנה", "אמרתי"]

abbrev address161 := words.drop 12

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 9).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 8 = ["גדולה", "הבטחה", "שהבטיחן", "הקב\"ה", "לנשים", "יותר", "מן", "האנשים"] ∧
     (words.drop 12).take 5 = ["נשים", "שאננות", "קומנה", "שמענה", "קולי"]) ∧
    (address161.take 5 = ["נשים","שאננות","קומנה","שמענה","קולי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 17).take 4 = ["בנות", "בוטחות", "האזנה", "אמרתי"]) ∧
    (address161.drop 5 = ["בנות","בוטחות","האזנה","אמרתי"] ∧ address161.length = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheParallelAddressesInIsaiah
