import VerifiedTalmud.Catalog
/-! 38b:1–2. The first flag marks a half-maidservant half-free woman, the second that people treated her as ownerless. Because they did, the court forced her master to free her. The first flag marks that she may marry a slave, the second a free man. A half-free woman may marry neither, so freeing her is the only remedy; an ordinary maidservant can be given to a slave. -/
namespace Talmud.HalfFreeWomanNoOneCouldMarry
open Catalog

def paragraph1 : List String := ["וכפו", "את", "רבה", "ועשאה", "בת", "חורין", "ואמר", "רב", "נחמן", "בר", "יצחק", "מנהג", "הפקר", "נהגו", "בה"]
def paragraph2 : List String := ["הכי", "השתא", "התם", "לא", "לעבד", "חזיא", "ולא", "לבן", "חורין", "חזיא", "הכא", "אפשר", "דמיחד", "לה", "לעבדיה", "ומנטר", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forcedFree (halfFree abused : Bool) : Bool := halfFree && abused
abbrev noRemedy (fitForSlave fitForFree : Bool) : Bool := !fitForSlave && !fitForFree

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 7).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 4 = ["מנהג", "הפקר", "נהגו", "בה"]) ∧
    (forcedFree true a = a ∧ forcedFree false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 8 = ["התם", "לא", "לעבד", "חזיא", "ולא", "לבן", "חורין", "חזיא"]) ∧
    (noRemedy false false = true ∧ noRemedy true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalfFreeWomanNoOneCouldMarry
