import VerifiedTalmud.Catalog
/-! 50a:11. During thirty days the seller retains service and the buyer has title. For the day-or-two rule Rabbi Yosei faces the rival tests represented by Rabbi Meir and Rabbi Yehuda. Each test selects just one of the two. Rabbi Yosei resolves each potential capital case leniently if either live reading protects that party. This admits both separately although neither single ownership test protects both. -/
namespace Talmud.DoubtInTheThirtyDayReservation
open Catalog

def words : List String := ["ר'", "יוסי", "אומר"]

def context50ap11 : List String := ["ר'", "יוסי", "אומר"]
def context50ap8 : List String := ["ר'", "מאיר", "אומר", "הראשון", "ישנו", "בדין", "יום", "או", "יומים", "מפני", "שהוא", "תחתיו", "והשני", "אינו", "בדין", "יום", "או", "יומים", "מפני", "שאינו", "תחתיו"]
def context50ap10 : List String := ["ר'", "יהודה", "אומר", "השני", "ישנו", "בדין", "יום", "או", "יומים", "מפני", "שהוא", "כספו", "הראשון", "אינו", "בדין", "יום", "או", "יומים", "שאינו", "כספו", "קסבר", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]
def context50ap7 : List String := ["דתניא", "המוכר", "את", "עבדו", "ופסק", "עמו", "שישמשנו", "שלשים", "יום"]
def context50bp1 : List String := ["שניהם", "ישנן", "בדין", "יום", "או", "יומים", "זה", "מפני", "שהוא", "תחתיו", "וזה", "מפני", "שהוא", "כספו", "ומספקא", "ליה", "אי", "קנין", "פירות", "כקנין", "הגוף", "דמי", "אי", "לאו", "כקנין", "הגוף", "דמי", "וספק", "נפשות", "להקל"]
def protectedBy (useControls seller : Bool) := useControls == seller
def underDoubt (seller : Bool) := protectedBy true seller || protectedBy false seller
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context50ap11.drop 0).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-meir» then decide ((context50ap8.drop 0).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context50ap10.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (useRight seller : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ר'", "יוסי", "אומר"]) ∧
    (((context50ap7.drop 4).take 5 = ["ופסק", "עמו", "שישמשנו", "שלשים", "יום"] ∧ (context50ap8.drop 3).take 6 = ["הראשון", "ישנו", "בדין", "יום", "או", "יומים"] ∧ (context50ap10.drop 3).take 6 = ["השני", "ישנו", "בדין", "יום", "או", "יומים"] ∧ (context50bp1.drop 0).take 6 = ["שניהם", "ישנן", "בדין", "יום", "או", "יומים"] ∧ (context50bp1.drop 14).take 16 = ["ומספקא", "ליה", "אי", "קנין", "פירות", "כקנין", "הגוף", "דמי", "אי", "לאו", "כקנין", "הגוף", "דמי", "וספק", "נפשות", "להקל"]) ∧ (protectedBy useRight seller ≠ protectedBy useRight (!seller) ∧ protectedBy true seller ≠ protectedBy false seller)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases useRight <;> cases seller <;> decide

theorem consequence (rule : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["ר'", "יוסי", "אומר"]) ∧
    (((context50ap7.drop 4).take 5 = ["ופסק", "עמו", "שישמשנו", "שלשים", "יום"] ∧ (context50bp1.drop 0).take 6 = ["שניהם", "ישנן", "בדין", "יום", "או", "יומים"] ∧ (context50bp1.drop 14).take 16 = ["ומספקא", "ליה", "אי", "קנין", "פירות", "כקנין", "הגוף", "דמי", "אי", "לאו", "כקנין", "הגוף", "דמי", "וספק", "נפשות", "להקל"]) ∧ (underDoubt true = true ∧ underDoubt false = true ∧ (protectedBy rule true && protectedBy rule false) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

end Talmud.DoubtInTheThirtyDayReservation
