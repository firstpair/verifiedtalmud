import VerifiedTalmud.Catalog
/-! 20b:7–8. The first flag records that what is consecrated already exists, the second follows Rabbi Meir. In the first clause the bull itself is consecrated for its value. Rav Yehuda, citing Rav, attributes the latter clause to Rabbi Meir; on the general rule it would not take effect. -/
namespace Talmud.ConsecratingWhatIsNotYetInTheWorld
open Catalog

def paragraph7 : List String := ["רישא", "וסיפא", "דקאמר", "דמי", "רישא", "דאמר", "יקדיש", "השור", "לדמיו", "וסיפא", "דקאמר", "לכשיבאו", "דמיו", "יקדשו"]
def paragraph8 : List String := ["והא", "אין", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "א\"ר", "יהודה", "אמר", "רב", "הא", "מני", "ר\"מ", "היא", "דאמר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]

def words : List String := paragraph7 ++ paragraph8
abbrev consecrationTakes (existsNow meirView : Bool) := existsNow || meirView

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["רישא", "דאמר", "יקדיש", "השור", "לדמיו"]) ∧
    (consecrationTakes true m = true ∧ (consecrationTakes false m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]) ∧
    (consecrationTakes false true = true ∧ consecrationTakes false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratingWhatIsNotYetInTheWorld
