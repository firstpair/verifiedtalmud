import VerifiedTalmud.Catalog
/-! 16b:2–3. The flags mark a large beast and one damaged for labor. The baraita forbids selling an undamaged large beast to gentiles even where small livestock is sold, refuting Rav Ḥanan bar Rava, who permitted it. The flags mark that the animal injures the public and that it is a lion or bear. The mishna’s stated reason is harm, so an animal that harms no one may be sold. -/
namespace Talmud.LargeBeastsAndRavHanansRefutation
open Catalog

def paragraph2 : List String := ["מיתיבי", "כשם", "שאין", "מוכרין", "להן", "בהמה", "גסה", "כך", "אין", "מוכרין", "להן", "חיה", "גסה", "ואפילו", "במקום", "שמוכרין", "להן", "בהמה", "דקה", "חיה", "גסה", "אין", "מוכרין", "להן", "תיובתא", "דרב", "חנן", "בר", "רבא", "תיובתא"]
def paragraph3 : List String := ["רבינא", "רמי", "מתניתין", "אברייתא", "ומשני", "תנן", "אין", "מוכרין", "להן", "דובין", "ואריות", "ולא", "כל", "דבר", "שיש", "בו", "נזק", "לרבים", "טעמא", "דאית", "ביה", "נזק", "הא", "לית", "ביה", "נזק", "מוכרין"]

def words : List String := paragraph2 ++ paragraph3
abbrev maySellLarge (largeBeast damaged : Bool) : Bool := !largeBeast || damaged
abbrev mishnaAllows (injuresPublic lionOrBear : Bool) : Bool := !injuresPublic && !lionOrBear

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 25).take 4 = ["דרב", "חנן", "בר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 19).take 10 = ["חיה", "גסה", "אין", "מוכרין", "להן", "תיובתא", "דרב", "חנן", "בר", "רבא"]) ∧
    (maySellLarge true false = false ∧ maySellLarge false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 48).take 9 = ["טעמא", "דאית", "ביה", "נזק", "הא", "לית", "ביה", "נזק", "מוכרין"]) ∧
    (mishnaAllows false false = true ∧ mishnaAllows true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LargeBeastsAndRavHanansRefutation
