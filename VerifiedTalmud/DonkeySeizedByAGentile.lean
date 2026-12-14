import VerifiedTalmud.Catalog
/-! 45a:4–6. The flags say the ruling follows Amemar, the buyer recognizes the donkey as the seller’s foal, and the gentile also seized the rider and saddle. The seller must rescue the donkey from the gentile. Even without these factors the seller need not rescue it, since the seizure is presumed extortion. -/
namespace Talmud.DonkeySeizedByAGentile
open Catalog

def paragraph4 : List String := ["מכריז", "רבא", "ואיתימא", "רב", "פפא", "דסלקין", "לעילא", "ודנחתין", "לתתא", "האי", "בר", "ישראל", "דזבין", "ליה", "חמרא", "לישראל", "חבריה", "וקא", "אתי", "עכו\"ם", "ואניס", "ליה", "מיניה", "דינא", "הוא", "דמפצי", "ליה", "מיניה"]
def paragraph5 : List String := ["ולא", "אמרן", "אלא", "שאינו", "מכיר", "בה", "שהיא", "בת", "חמורו", "אבל", "מכיר", "בה", "שהיא", "בת", "חמורו", "לא", "ולא", "אמרן", "אלא", "דלא", "אניס", "ליה", "לדידיה", "ולאוכפא", "אבל", "אניס", "ליה", "לדידיה", "ולאוכפא", "לא"]
def paragraph6 : List String := ["אמימר", "אמר", "אפילו", "ליכא", "כל", "הני", "לא", "מאי", "טעמא", "מידע", "ידע", "דסתם", "עובד", "כוכבים", "אנס", "הוא", "שנאמר", "(תהלים", "קמד,", "ח)", "אשר", "פיהם", "דבר", "שוא", "וימינם", "ימין", "שקר:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustRescue (followsAmemar recognizes seizedRider : Bool) : Bool := !followsAmemar && !recognizes && !seizedRider

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מכריז", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["ואיתימא", "רב", "פפא"]) else
  if p = «amemar» then decide ((words.drop 58).take 2 = ["אמימר", "אמר"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 23).take 5 = ["דינא", "הוא", "דמפצי", "ליה", "מיניה"]) ∧
    (mustRescue false false false = true ∧ mustRescue false true s = false ∧ mustRescue false r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 60).take 5 = ["אפילו", "ליכא", "כל", "הני", "לא"]) ∧
    (mustRescue true r s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.DonkeySeizedByAGentile
