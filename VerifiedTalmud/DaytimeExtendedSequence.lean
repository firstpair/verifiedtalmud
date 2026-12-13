import VerifiedTalmud.Catalog
/-! 72b:5–6. Rabbi Elazar’s objection expressly adds the four consecutive days after day eight. This concerns the scope of the cited text. The original day and the four extensions exhaust this inclusive interval without implying a limit beyond it. -/
namespace Talmud.DaytimeExtendedSequence
open Catalog

def paragraph5 : List String := ["ואיתיביה", "רבי", "אלעזר", "לרבי", "יוחנן", "אין", "לי", "אלא", "נימול", "לשמיני", "שאין", "נימול", "אלא", "ביום", "מנין", "לרבות", "לתשעה", "לעשרה", "לאחד", "עשר", "לשנים", "עשר", "(מנין)", "תלמוד", "לומר", "וביום"]
def paragraph6 : List String := ["ואפילו", "למאן", "דלא", "דריש", "וא'ו", "וא\"ו", "וה\"י", "דריש", "אישתיק"]

def words : List String := paragraph5 ++ paragraph6
def delayed : List Nat := [9,10,11,12]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 2 = ["נימול", "לשמיני"] ∧
     (words.drop 16).take 6 = ["לתשעה", "לעשרה", "לאחד", "עשר", "לשנים", "עשר"]) ∧
    (d ∈ delayed ↔ 8 < d ∧ d ≤ 12) := by
  refine ⟨by decide, ?_⟩
  simp only [delayed, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["שאין", "נימול", "אלא", "ביום"] ∧
     (words.drop 23).take 3 = ["תלמוד", "לומר", "וביום"] ∧
     (words.drop 34).take 1 = ["אישתיק"]) ∧
    (d ∈ 8 :: delayed ↔ 8 ≤ d ∧ d ≤ 12) := by
  refine ⟨by decide, ?_⟩
  simp only [delayed, List.mem_cons, List.not_mem_nil, or_false]
  omega

end Talmud.DaytimeExtendedSequence
