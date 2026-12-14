import VerifiedTalmud.Catalog
/-! 33a:1–3. The flag selects Rabbi’s view; the penalty is coded 2 for death at the hand of Heaven and 1 for a mere warning. Rabbi says death, the Rabbis a warning. The flag marks the analogy with teruma, the result the measure coded 1 for an olive-bulk. Rabbi Abbahu: Rabbi learns “sin” from teruma, so as teruma is punished by death and measured by an olive-bulk, so is misuse. -/
namespace Talmud.DeathForIntentionalMisuse
open Catalog

def paragraph1 : List String := ["הזיד", "במעילה", "במיתה", "רבי", "היא", "דתניא", "הזיד", "במעילה", "רבי", "אומר", "במיתה", "וחכמים", "אומרים", "באזהרה"]
def paragraph2 : List String := ["מאי", "טעמא", "דרבי", "אמר", "רבי", "אבהו", "גמר", "חטא", "חטא", "מתרומה", "מה", "תרומה", "במיתה", "אף", "מעילה", "במיתה"]
def paragraph3 : List String := ["ומינה", "מה", "תרומה", "בכזית", "אף", "מעילה", "בכזית"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev punishment (rabiView : Bool) : Nat := if rabiView then 2 else 1
abbrev minimum (fromTeruma : Bool) : Nat := if fromTeruma then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["רבי", "אומר", "במיתה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 19).take 3 = ["אבהו", "גמר", "חטא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 8 = ["הזיד", "במעילה", "רבי", "אומר", "במיתה", "וחכמים", "אומרים", "באזהרה"]) ∧
    (punishment true = 2 ∧ punishment false = 1 ∧ (punishment r = 2 → r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 20).take 10 = ["גמר", "חטא", "חטא", "מתרומה", "מה", "תרומה", "במיתה", "אף", "מעילה", "במיתה"]) ∧
    (minimum true = 1 ∧ (minimum t = 1 → t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DeathForIntentionalMisuse
