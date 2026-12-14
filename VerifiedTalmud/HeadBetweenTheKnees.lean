import VerifiedTalmud.Catalog
/-! 26a:13. The second flag is someone appointed to wake him, which Rav Mesharshiya rejects; the first is sitting with the head between the knees, which permits a nap in phylacteries. The second flag is a fixed measure that would make only long sleep count; Rava denies it. -/
namespace Talmud.HeadBetweenTheKnees
open Catalog

def words : List String := ["מתקיף", "ליה", "רב", "משרשיא", "ערביך", "ערבא", "צריך", "אלא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "במניח", "ראשו", "בין", "ברכיו", "עסקינן", "רבא", "אמר", "אין", "קבע", "לשינה"]

abbrev mayNapInTefillin (headBetweenKnees guarantor : Bool) := headBetweenKnees
abbrev napOutsideSukka (brief fixedMeasureForSleep : Bool) := brief && fixedMeasureForSleep

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 2).take 2 = ["רב", "משרשיא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["ערביך", "ערבא", "צריך"]) ∧
    (mayNapInTefillin true g = true ∧ mayNapInTefillin false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["אין", "קבע", "לשינה"]) ∧
    (napOutsideSukka b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HeadBetweenTheKnees
