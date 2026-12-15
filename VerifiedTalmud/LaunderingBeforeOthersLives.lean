import VerifiedTalmud.Catalog
/-! 81a:6–7. The first flag marks water the townspeople need for laundering, the second water others need for drinking. Rabbi Yosei gives the townspeople’s laundering precedence over the lives of others. Issi bar Yehuda missed his academy for three days because he did not know the source; Rabbi Yosei’s son, not separately catalogued, supplies it. The first flag marks that a beast is already included in “animals”, the second that ordinary livelihood is obvious. With both readings excluded, “their beasts” means laundering, because grime causes suffering. -/
namespace Talmud.LaunderingBeforeOthersLives
open Catalog

def paragraph6 : List String := ["איסי", "בר", "יהודה", "לא", "אתא", "למתיבתא", "דר'", "יוסי", "תלתא", "יומי", "אשכחיה", "ורדימוס", "בר'", "יוסי", "א\"ל", "מאי", "טעמא", "לא", "אתי", "מר", "לבי", "מדרשא", "דאבא", "הא", "תלתא", "יומין", "א\"ל", "כי", "טעמיה", "דאבוך", "לא", "ידענא", "היכא", "איתאי", "א\"ל", "לימא", "מר", "מאי", "קא\"ל", "דלמא", "ידענא", "טעמיה", "א\"ל", "הא", "דתניא", "ר'", "יוסי", "אומר", "כביסתן", "קודמין", "לחיי", "אחרים", "קרא", "מנלן"]
def paragraph7 : List String := ["א\"ל", "דכתיב", "(במדבר", "לה,", "ג)", "ומגרשיהם", "יהיו", "לבהמתם", "וגו'", "מאי", "חייתם", "אילימא", "חיה", "והלא", "חיה", "בכלל", "בהמה", "היא", "אלא", "מאי", "חייתם", "חיותא", "ממש", "פשיטא", "אלא", "לאו", "כביסה", "דהא", "איכא", "צערא", "דערבוביתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev launderingFirst (citizensLaunder othersDrink : Bool) : Bool := citizensLaunder || !othersDrink
abbrev meansLaundering (beastInAnimal livelihoodObvious : Bool) : Bool := beastInAnimal && livelihoodObvious

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 0).take 3 = ["איסי", "בר", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 4 = ["כביסתן", "קודמין", "לחיי", "אחרים"]) ∧
    (launderingFirst true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 81).take 4 = ["דהא", "איכא", "צערא", "דערבוביתא"]) ∧
    (meansLaundering true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaunderingBeforeOthersLives
