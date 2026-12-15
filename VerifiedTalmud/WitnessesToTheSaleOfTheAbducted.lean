import VerifiedTalmud.Catalog
/-! 86b:1–2. They can say they came only to have him flogged; the later witnesses did the whole matter. The first flag is that the witnesses can say they came to flog; the second that their testimony brought about the execution. If so, the witnesses to the sale of an abducted person should also be executed, since the witnesses to the abduction can say they came to flog. Ḥizkiya is taken to be Ḥizkiya son of Rabbi Ḥiyya. The first flag is that the witnesses can say they came to flog; the second that their testimony brought about the execution. -/
namespace Talmud.WitnessesToTheSaleOfTheAbducted
open Catalog

def paragraph1 : List String := ["להלקותו", "באנו", "והני", "אחריני", "כולי", "דבר", "קא", "עבדי", "ליה"]
def paragraph2 : List String := ["מתקיף", "לה", "רב", "פפא", "אי", "הכי", "עידי", "מכירה", "נמי", "ליקטליה", "מתוך", "שיכולין", "עידי", "גניבה", "לומר", "להלקותו", "באנו", "וכי", "תימא", "דקסבר", "חזקיה", "דלא", "לקי"]

def words : List String := paragraph1 ++ paragraph2
abbrev executed (couldSayFlogging causedWhole : Bool) : Bool := causedWhole && !couldSayFlogging

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 29).take 1 = ["חזקיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 2 = ["להלקותו", "באנו"]) ∧
    (executed false true = true ∧ executed true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 13).take 6 = ["אי", "הכי", "עידי", "מכירה", "נמי", "ליקטליה"]) ∧
    (executed false true = true ∧ executed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WitnessesToTheSaleOfTheAbducted
