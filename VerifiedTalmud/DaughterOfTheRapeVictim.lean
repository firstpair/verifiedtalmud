import VerifiedTalmud.Catalog
/-! 87b:2–3. The flags mark a derivation from the word henna and one from zimma. Rava reports from Rav Yitzḥak bar Avudimi the analogy of henna and henna, which suffices on its own. The analogy of “lewdness” and “lewdness” also yields the prohibition, so either derivation is enough; without any derivation it would not be stated. -/
namespace Talmud.DaughterOfTheRapeVictim
open Catalog

def paragraph2 : List String := ["דאמר", "רבא", "א\"ל", "רב", "יצחק", "בר", "אבודימי", "אתיא", "הנה", "הנה"]
def paragraph3 : List String := ["אתיא", "זימה", "זימה"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbidden (fromHenna fromZimma : Bool) : Bool := fromHenna || fromZimma

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 3).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 7).take 3 = ["אתיא", "הנה", "הנה"]) ∧
    (forbidden true z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 10).take 3 = ["אתיא", "זימה", "זימה"]) ∧
    (forbidden h true = true ∧ forbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DaughterOfTheRapeVictim
