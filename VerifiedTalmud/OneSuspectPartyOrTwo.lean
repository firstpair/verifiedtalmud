import VerifiedTalmud.Catalog
/-! 44b:12. Group the specified prior oaths separately from the listed disqualifying conduct. Either ground suffices for transfer if the recipient is eligible. For two suspect litigants distinguish Rabbi Yosei’s return of the oath from Rabbi Meir’s division. Leave the interpretation of its original place open. -/
namespace Talmud.OneSuspectPartyOrTwo
open Catalog

def words : List String := ["שכנגדו", "חשוד", "על", "השבועה", "כיצד"]

def context45ap2 : List String := ["היו", "שניהן", "חשודין", "חזרה", "השבועה", "למקומה", "דברי", "רבי", "יוסי", "רבי", "מאיר", "אומר", "יחלוקו"]
def context45ap1 : List String := ["אחת", "שבועת", "העדות", "ואחת", "שבועת", "הפקדון", "ואפילו", "שבועת", "שוא", "היה", "אחד", "מהן", "משחק", "בקוביא", "ומלוה", "ברבית", "ומפריחי", "יונים", "וסוחרי", "שביעית", "שכנגדו", "נשבע", "ונוטל"]
inductive Result where
  | ordinary | opposite | original | divide
  deriving DecidableEq
def decideOath (falseOath listedConduct otherSuspect meir : Bool) :=
  if falseOath || listedConduct then
    if otherSuspect then (if meir then Result.divide else Result.original)
    else Result.opposite
  else Result.ordinary
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context45ap2.drop 6).take 3 = ["דברי", "רבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((context45ap2.drop 9).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (o c other meir : Bool) :
    ((words.drop 0).take 5 = ["שכנגדו", "חשוד", "על", "השבועה", "כיצד"]) ∧
    (((context45ap1.drop 0).take 9 = ["אחת", "שבועת", "העדות", "ואחת", "שבועת", "הפקדון", "ואפילו", "שבועת", "שוא"] ∧ (context45ap1.drop 12).take 11 = ["משחק", "בקוביא", "ומלוה", "ברבית", "ומפריחי", "יונים", "וסוחרי", "שביעית", "שכנגדו", "נשבע", "ונוטל"]) ∧ (decideOath o c other meir = .opposite ↔ (o = true ∨ c = true) ∧ other = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> cases other <;> cases meir <;> decide

theorem consequence (o c other : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["שכנגדו", "חשוד", "על", "השבועה", "כיצד"]) ∧
    (((context45ap1.drop 0).take 9 = ["אחת", "שבועת", "העדות", "ואחת", "שבועת", "הפקדון", "ואפילו", "שבועת", "שוא"] ∧ (context45ap1.drop 12).take 11 = ["משחק", "בקוביא", "ומלוה", "ברבית", "ומפריחי", "יונים", "וסוחרי", "שביעית", "שכנגדו", "נשבע", "ונוטל"] ∧ (context45ap2.drop 0).take 6 = ["היו", "שניהן", "חשודין", "חזרה", "השבועה", "למקומה"] ∧ (context45ap2.drop 12).take 1 = ["יחלוקו"]) ∧ (decideOath o c other false ≠ decideOath o c other true ↔ (o = true ∨ c = true) ∧ other = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> cases other <;> decide

end Talmud.OneSuspectPartyOrTwo
