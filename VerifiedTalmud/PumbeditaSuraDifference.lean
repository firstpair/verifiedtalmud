import VerifiedTalmud.Catalog
/-! 60b:21. Rav Naḥman bar Yitzḥak’s mnemonic determines Sura’s figure from Pumbedita’s twenty-four in the discussion of Rabbi Ḥiyya. The same two counts cannot satisfy the mnemonic in both directions. Pumbedita must be the larger number. -/
namespace Talmud.PumbeditaSuraDifference
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "אי", "לאו", "דקרו", "לי", "בבלאי", "שרי", "איסורי", "שרינא", "ביה", "טובא", "וכמה", "בפומבדיתא", "אמרין", "עשרין", "וארבע", "בסורא", "אמרין", "עשרין", "ותרתין", "אמר", "רב", "נחמן", "בר", "יצחק", "וסימניך", "עד", "דאתא", "מפומבדיתא", "לסורא", "חסר", "תרתי:"]

def mnemonic (p s : Nat) := p = s + 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 8 = ["בפומבדיתא", "אמרין", "עשרין", "וארבע", "בסורא", "אמרין", "עשרין", "ותרתין"] ∧
     (words.drop 32).take 2 = ["חסר", "תרתי:"]) ∧
    (mnemonic 24 s ↔ s = 22) := by
  refine ⟨by decide, ?_⟩
  unfold mnemonic
  omega

theorem consequence (p s : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 6 = ["עד", "דאתא", "מפומבדיתא", "לסורא", "חסר", "תרתי:"]) ∧
    (mnemonic p s → s < p ∧ ¬ mnemonic s p) := by
  refine ⟨by decide, ?_⟩
  unfold mnemonic
  omega

end Talmud.PumbeditaSuraDifference
