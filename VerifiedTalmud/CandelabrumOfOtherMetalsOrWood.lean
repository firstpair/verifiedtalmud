import VerifiedTalmud.Catalog
/-! 28b:10. Silver, copper, iron, tin and lead: one each, five in all. The flag marks a wooden candelabrum. Rabbi Yosei son of Rabbi Yehuda permits even wood, against the first tanna. -/
namespace Talmud.CandelabrumOfOtherMetalsOrWood
open Catalog

def words : List String := ["אדרבה", "סמי", "דידך", "מקמי", "דידי", "לא", "ס\"ד", "דתניא", "אין", "לו", "זהב", "מביא", "אף", "של", "כסף", "של", "נחשת", "של", "ברזל", "ושל", "בדיל", "ושל", "עופרת", "רבי", "יוסי", "ברבי", "יהודה", "מכשיר", "אף", "בשל", "עץ"]

abbrev metals (silver copper iron tin lead : Nat) : Nat := silver + copper + iron + tin + lead
abbrev fitMaterial (p : Person) (wood : Bool) : Bool := !wood || decide (p = «rabbi-yose-b-yehudah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 23).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 13).take 10 = ["של", "כסף", "של", "נחשת", "של", "ברזל", "ושל", "בדיל", "ושל", "עופרת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → metals a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold metals
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 23).take 8 = ["רבי", "יוסי", "ברבי", "יהודה", "מכשיר", "אף", "בשל", "עץ"]) ∧
    (fitMaterial «rabbi-yose-b-yehudah» w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CandelabrumOfOtherMetalsOrWood
