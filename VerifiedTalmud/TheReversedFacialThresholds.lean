import VerifiedTalmud.Catalog
/-! 23b:9. Follow the aligned reading of Meir as accepting even one feature. A recognizable portion meets both standards. Take the reply to the baraita as acceptance of the stated ordering. The narrower test implies the broader one. -/
namespace Talmud.TheReversedFacialThresholds
open Catalog

def words : List String := ["אמר", "לו", "לרב", "ירמיה", "בר", "אבא", "והא", "איפכא", "תניא", "ר\"מ", "אומר", "כל", "צורת", "וחכ\"א", "מצורת", "אמר", "להו", "אי", "תניא", "תניא"]

inductive Form where | absent | trace | recognizable deriving DecidableEq
abbrev counts (meir : Bool) (form : Form) := form = .recognizable ∨ (meir = true ∧ form = .trace)

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 4 = ["לרב", "ירמיה", "בר", "אבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (f : Form) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 9 = ["והא", "איפכא", "תניא", "ר\"מ", "אומר", "כל", "צורת", "וחכ\"א", "מצורת"]) ∧
    ((counts true f ∧ ¬ counts false f) ↔ f = .trace) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Form) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 3 = ["אי", "תניא", "תניא"]) ∧
    (counts false f → counts true f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheReversedFacialThresholds
