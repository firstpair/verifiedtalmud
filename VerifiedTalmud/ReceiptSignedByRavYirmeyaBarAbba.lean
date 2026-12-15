import VerifiedTalmud.Catalog
/-! 167b:15–16. First flag: her name matched the receipt; second: the witnesses had been told she was another woman. He said he too had asked and was told she had only aged, so the receipt stands. First flag: the Sages said a rule; second: Abaye adds a qualification (“although the Sages said”). His qualification applies only where both hold. -/
namespace Talmud.ReceiptSignedByRavYirmeyaBarAbba
open Catalog

def paragraph15 : List String := ["ההוא", "תברא", "דהוה", "חתים", "עלה", "רב", "ירמיה", "בר", "אבא", "אתיא", "לקמיה", "ההיא", "איתתא", "אמרה", "ליה", "לאו", "אנא", "הואי", "אמר", "אנא", "נמי", "אמרי", "להו", "לאו", "איהי", "היא", "ואמרו", "לי", "מיקש", "הוא", "דקשא", "לה", "ובגר", "לה", "קלא"]
def paragraph16 : List String := ["אמר", "אביי", "אע\"ג", "דאמור", "רבנן"]

def words : List String := paragraph15 ++ paragraph16
abbrev believed (sameName toldOtherwise : Bool) : Bool := sameName && !toldOtherwise
abbrev qualifies (sagesSaid abayeAdds : Bool) : Bool := sagesSaid && abayeAdds

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 5).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «abaye» then decide ((words.drop 36).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 4 = ["מיקש", "הוא", "דקשא", "לה"]) ∧
    (believed true false = true ∧ believed s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 35).take 2 = ["אמר", "אביי"]) ∧
    (qualifies true true = true ∧ qualifies s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReceiptSignedByRavYirmeyaBarAbba
