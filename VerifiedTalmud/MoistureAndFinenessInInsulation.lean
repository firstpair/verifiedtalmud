import VerifiedTalmud.Catalog
/-! 49a:4–5. Represent the two materials in Rabbi Oshaya’s teaching and compare each at the same moisture level. Take coarse chaff as allowed in both accounts and compare the explicit dispute over fine chaff. -/
namespace Talmud.MoistureAndFinenessInInsulation
open Catalog

def paragraph4 : List String := ["והא", "דתני", "רבי", "אושעיא", "טומנין", "בכסות", "יבשה", "ובפירות", "יבשין", "אבל", "לא", "בכסות", "לחה", "ולא", "בפירות", "לחין", "כסות", "לחה", "מחמת", "עצמה", "היכי", "משכחת", "לה", "ממרטא", "דביני", "אטמי:"]
def paragraph5 : List String := ["מתני׳", "טומנין", "בכסות", "ובפירות", "בכנפי", "יונה", "ובנסורת", "של", "חרשים", "ובנעורת", "של", "פשתן", "דקה", "רבי", "יהודה", "אוסר", "בדקה", "ומתיר", "בגסה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev insulation (garment moist : Bool) := if garment then !moist else !moist
abbrev flax (strict fine : Bool) := !(strict && fine)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 2).take 2 = ["רבי", "אושעיא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 14 = ["רבי", "אושעיא", "טומנין", "בכסות", "יבשה", "ובפירות", "יבשין", "אבל", "לא", "בכסות", "לחה", "ולא", "בפירות", "לחין"]) ∧
    (insulation true m = insulation false m ∧ (insulation true m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 10 = ["ובנעורת", "של", "פשתן", "דקה", "רבי", "יהודה", "אוסר", "בדקה", "ומתיר", "בגסה:"]) ∧
    (flax false f ≠ flax true f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MoistureAndFinenessInInsulation
