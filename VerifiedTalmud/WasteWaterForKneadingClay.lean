import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 79a:7. The Rabbis agree with Rabbi Shimon (the Tanna Rabbi Shimon bar Yoḥai) that the measure is a quarter log: whoever carries out at least that much is liable. The first flag marks a use for kneading clay, the second that people take the trouble for that amount. Rabbi Yirmeya explains that it is fit for kneading clay. -/
namespace Talmud.WasteWaterForKneadingClay
open Catalog

def words : List String := ["והרי", "טיט", "דמקמי", "דליגבליה", "תניא", "מודים", "חכמים", "לרבי", "שמעון", "במוציא", "שופכין", "לרה\"ר", "ששיעורן", "ברביעית", "והוינן", "[בה]", "שופכין", "למאי", "חזו", "וא\"ר", "ירמיה", "לגבל", "בהן", "את", "הטיט", "ואילו", "בתר", "דגבליה", "תניא", "טיט", "כדי", "לעשות", "בהן", "פי", "כור", "התם", "נמי", "כדאמרן", "לפי", "שאין", "אדם", "טורח", "(בהן)", "לגבל", "את", "הטיט", "לעשות", "בו", "פי", "כור"]

abbrev liable (amount measure : Nat) : Bool := decide (measure ≤ amount)
abbrev fitUse (kneadsClay worthTheEffort : Bool) : Bool := kneadsClay && worthTheEffort

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["לרבי", "שמעון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 1 = ["ירמיה"]) else
  false

theorem textualCase (q : Nat) :
    (participant «rabbi-yirmeyah» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 2 = ["ששיעורן", "ברביעית"]) ∧
    (liable q q = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [liable]

theorem consequence (w : Bool) :
    (participant «rabbi-yirmeyah» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 4 = ["לגבל", "בהן", "את", "הטיט"]) ∧
    (fitUse true w = w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WasteWaterForKneadingClay
