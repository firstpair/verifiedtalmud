import VerifiedTalmud.Catalog
/-! 37a:10–13. From “their blood” and “their fat” in the plural: firstborn, animal tithe and Paschal offering; Rabbi Yishmael applies the verse to the firstborn only. The owners eat the tithe and the Paschal offering, so the plural teaches both an unblemished and a blemished firstborn. The first flag marks Rabbi Yose’s view, the second that owners eat the tithe and the Paschal offering. -/
namespace Talmud.BlemishedFirstbornFleshToThePriest
open Catalog

def paragraph10 : List String := ["דתניא", "רבי", "יוסי", "הגלילי", "אומר", "דמו", "לא", "נאמר", "אלא", "דמם", "חלבו", "לא", "נאמר", "אלא", "חלבם", "לימד", "על", "בכור", "מעשר", "ופסח", "שטעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
def paragraph11 : List String := ["ורבי", "ישמעאל", "האי", "קרא", "מפיק", "ליה", "להכי", "ומפיק", "ליה", "להכי", "תרי", "תנאי", "אליבא", "דרבי", "ישמעאל"]
def paragraph12 : List String := ["בשלמא", "לרבי", "ישמעאל", "דמוקים", "לה", "כוליה", "בבכור", "היינו", "דכתיב", "(במדבר", "יח,", "יח)", "ובשרם", "יהיה", "לך"]
def paragraph13 : List String := ["אלא", "לרבי", "יוסי", "דמוקי", "ליה", "נמי", "במעשר", "ופסח", "מעשר", "ופסח", "בעלים", "אכלי", "ליה", "מאי", "ובשרם", "יהיה", "לך", "אחד", "תם", "ואחד", "בעל", "מום"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev offeringsCovered (yoseView : Bool) : Nat := if yoseView then 3 else 1
abbrev verseCoversBlemished (yoseView ownersEatTithePesach : Bool) := yoseView && ownersEatTithePesach

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 5 = ["דתניא", "רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 3 = ["ורבי", "ישמעאל", "האי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 11 = ["לימד", "על", "בכור", "מעשר", "ופסח", "שטעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]) ∧
    (offeringsCovered true = 3 ∧ offeringsCovered false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 73).take 5 = ["אחד", "תם", "ואחד", "בעל", "מום"]) ∧
    (verseCoversBlemished true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BlemishedFirstbornFleshToThePriest
