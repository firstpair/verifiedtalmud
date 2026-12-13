import VerifiedTalmud.Catalog
/-! 8a:6. Rav Huna bar Aḥa reports Rabbi Elazar’s distinction. The case with two earlier sightings requires the offering under the shared premise about night. Over the two counts discussed, failure to incur the additional obligation identifies the three-sighting case. -/
namespace Talmud.NightAndEarlierSightings
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "אחא", "א\"ר", "אלעזר", "הני", "תנאי", "סברי", "לילה", "מחוסר", "זמן", "והא", "דתניא", "מביא", "בזב", "בעל", "ב'", "ראיות", "והדתניא", "אין", "מביא", "בזב", "בעל", "ג'", "ראיות"]

def additional (earlier : Nat) := earlier = 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 6 = ["הני", "תנאי", "סברי", "לילה", "מחוסר", "זמן"] ∧
     (words.drop 15).take 5 = ["מביא", "בזב", "בעל", "ב'", "ראיות"]) ∧
    (additional 2 ∧ ¬additional 3) := by
  refine ⟨by decide, ?_⟩
  unfold additional
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 6 = ["אין", "מביא", "בזב", "בעל", "ג'", "ראיות"]) ∧
    (2 ≤ n → n ≤ 3 → (¬ additional n ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold additional
  omega

end Talmud.NightAndEarlierSightings
