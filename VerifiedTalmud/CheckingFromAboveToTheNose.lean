import VerifiedTalmud.Catalog
/-! 85a:12. The flags mark digging from above and a nose already checked. Rav Pappa limits the dispute to digging from below; from above, once the nose is checked there is nothing more to check. The flags mark breath in the nose and digging from below. The verse places the breath of life in the nostrils. -/
namespace Talmud.CheckingFromAboveToTheNose
open Catalog

def words : List String := ["אמר", "רב", "פפא", "מחלוקת", "ממטה", "למעלה", "אבל", "ממעלה", "למטה", "כיון", "דבדק", "ליה", "עד", "חוטמו", "שוב", "אינו", "צריך", "דכתיב", "כל", "אשר", "נשמת", "רוח", "חיים", "באפיו"]

abbrev enoughAtNose (fromAbove checkedNose : Bool) := fromAbove && checkedNose
abbrev alive (breathInNose fromBelow : Bool) := breathInNose || fromBelow

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 8 = ["אבל", "ממעלה", "למטה", "כיון", "דבדק", "ליה", "עד", "חוטמו"]) ∧
    (enoughAtNose true true = true ∧ enoughAtNose false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 6 = ["כל", "אשר", "נשמת", "רוח", "חיים", "באפיו"]) ∧
    (alive true b = true ∧ alive false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CheckingFromAboveToTheNose
