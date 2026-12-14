import VerifiedTalmud.Catalog
/-! 20b:11–13. The baraita that calls the two oaths one is read as equating their lashes. Each is a prohibition, which is why the teaching seems obvious; the answer refers to what Rav Pappa said to Abaye about “will not hold guiltless.” -/
namespace Talmud.LashesForVainAndFalseOaths
open Catalog

def paragraph11 : List String := ["אלא", "כשם", "שלוקה", "על", "שוא", "כך", "לוקה", "נמי", "על", "שקר"]
def paragraph12 : List String := ["כלפי", "לייא", "אלא", "אימא", "כשם", "שלוקה", "על", "שקר", "כך", "לוקה", "נמי", "על", "שוא"]
def paragraph13 : List String := ["פשיטא", "האי", "לאו", "והאי", "לאו", "מהו", "דתימא", "כדאמר", "ליה", "רב", "פפא", "לאביי", "לא", "ינקה", "כלל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev flogged (vain falseOath : Bool) := vain || falseOath
abbrev prohibitions (vain falseOath : Bool) : Nat := vain.toNat + falseOath.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 32).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 9 = ["כשם", "שלוקה", "על", "שקר", "כך", "לוקה", "נמי", "על", "שוא"]) ∧
    (flogged true false = true ∧ flogged false true = true ∧ flogged false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 5 = ["פשיטא", "האי", "לאו", "והאי", "לאו"]) ∧
    (prohibitions true true = 2 ∧ prohibitions true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesForVainAndFalseOaths
