import VerifiedTalmud.Catalog
/-! 35a:5–6. The flags mark that the one who caused the blemish was a gentile and that he may be confused with an adult Jew. The concern arises only with both; a minor is not confused with an adult. The flags mark that the bystanders said “if a blemish is made in it” and that the quaestor then made one. That is like telling him to go and make a blemish, so it is forbidden. -/
namespace Talmud.BlemishAtTheQuaestorsWord
open Catalog

def paragraph5 : List String := ["ואי", "אשמועינן", "קטן", "משום", "דלא", "אתי", "לאיחלופי", "בגדול", "אבל", "עובד", "כוכבים", "דאתי", "לאיחלופי", "בגדול", "אימא", "לא", "צריכא"]
def paragraph6 : List String := ["א\"ר", "חסדא", "אמר", "רב", "קטינא", "לא", "שנו", "אלא", "דא\"ל", "אא\"כ", "היה", "בו", "מום", "אבל", "אם", "א\"ל", "אם", "נעשה", "בו", "מום", "כמאן", "דא\"ל", "זיל", "עביד", "ביה", "מומא", "דמי"]

def words : List String := paragraph5 ++ paragraph6
abbrev mightConfuse (gentile looksAdult : Bool) : Bool := gentile && looksAdult
abbrev forbiddenBlemish (saidIfMade quaestorActs : Bool) : Bool := saidIfMade && quaestorActs

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 18).take 1 = ["חסדא"]) else
  if p = «rav-ketina» then decide ((words.drop 21).take 1 = ["קטינא"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 11).take 3 = ["דאתי", "לאיחלופי", "בגדול"]) ∧
    (mightConfuse g a = true ↔ g = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence (s q : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 39).take 5 = ["זיל", "עביד", "ביה", "מומא", "דמי"]) ∧
    (forbiddenBlemish s q = true ↔ s = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

end Talmud.BlemishAtTheQuaestorsWord
