import VerifiedTalmud.Catalog
/-! 75b:7. Let n be the number of positions in the matter. One chain is stated first and each “some say” adds another. The chains are counted, not ranked. -/
namespace Talmud.ThreeDisputesReported
open Catalog

def words : List String := ["אלא", "כי", "אתא", "רבין", "אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ואמרי", "לה", "אמר", "ר'", "אבא", "בר", "זבדא", "אמר", "רבי", "חנינא", "ואמרי", "לה", "אמר", "ר'", "יעקב", "בר", "אידי", "אמר", "רבי", "יהושע", "בן", "לוי", "שלש", "מחלוקות", "בדבר"]

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 3).take 1 = ["רבין"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 6).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 15).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 20).take 1 = ["חנינא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 25).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 30).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 33).take 3 = ["שלש", "מחלוקות", "בדבר"]) ∧
    (n = 3 → 2 < n ∧ n < 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (first others : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 3 = ["ואמרי", "לה", "אמר"] ∧
     (words.drop 11).take 3 = ["ואמרי", "לה", "אמר"]) ∧
    (first = 1 → others = 2 → first + others = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeDisputesReported
