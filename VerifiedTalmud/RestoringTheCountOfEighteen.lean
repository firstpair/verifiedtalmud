import VerifiedTalmud.Catalog
/-! 17a:4. Use one for each decree counted. Keep the drawn-water decision fixed as the goad item is withdrawn. Rav Nahman bar Yitzhak adds the Samaritan daughters decree and invokes Rabbi Meir on drawn water. Both entries are needed when sixteen others are counted. -/
namespace Talmud.RestoringTheCountOfEighteen
open Catalog

def words : List String := ["ולר'", "טרפון", "דאמר", "אקפח", "את", "בני", "שהלכה", "זו", "מקופחת", "בצרו", "להו", "א\"ר", "נחמן", "בר", "יצחק", "אף", "בנות", "כותים", "נדות", "מעריסתן", "בו", "ביום", "גזרו", "ובאידך", "ס\"ל", "כר'", "מאיר:"]

abbrev tally2019 (shared goad daughters water : Nat) := shared + goad + daughters + water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 2 = ["ולר'", "טרפון"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 11).take 4 = ["א\"ר", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 2 = ["כר'", "מאיר:"]) else
  false

theorem textualCase (s w : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["שהלכה", "זו", "מקופחת", "בצרו", "להו"]) ∧
    (tally2019 s 1 0 w = 18 → tally2019 s 0 0 w = 17) := by
  refine ⟨by decide, ?_⟩
  unfold tally2019
  omega

theorem consequence (d w : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 12 = ["אף", "בנות", "כותים", "נדות", "מעריסתן", "בו", "ביום", "גזרו", "ובאידך", "ס\"ל", "כר'", "מאיר:"]) ∧
    (d ≤ 1 → w ≤ 1 → (tally2019 16 0 d w = 18 ↔ d = 1 ∧ w = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold tally2019
  omega

end Talmud.RestoringTheCountOfEighteen
