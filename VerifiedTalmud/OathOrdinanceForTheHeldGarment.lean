import VerifiedTalmud.Catalog
/-! 5b:8–10. The first flag marks that each holds half; the second marks the Sages’ ordinance, without which holding alone would decide. The Gemara does not infer suspicion about an oath from suspicion about money; the second flag would mark that inference, which is not drawn. -/
namespace Talmud.OathOrdinanceForTheHeldGarment
open Catalog

def paragraph8 : List String := ["וכי", "מאחר", "שזה", "תפוס", "ועומד", "וזה", "תפוס", "ועומד", "שבועה", "זו", "למה", "אמר", "ר'", "יוחנן", "שבועה", "זו", "תקנת", "חכמים", "היא", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ותוקף", "בטליתו", "של", "חבירו", "ואומר", "שלי", "הוא"]
def paragraph9 : List String := ["ונימא", "מיגו", "דחשיד", "אממונא", "חשיד", "נמי", "אשבועתא"]
def paragraph10 : List String := ["לא", "אמרינן", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא", "דאי", "לא", "תימא", "הכי", "האי", "דאמר", "רחמנא", "מודה", "מקצת", "הטענה", "ישבע", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev oathImposed (bothHolding decree : Bool) := bothHolding && decree
abbrev oathBarred (suspectMoney migo : Bool) := suspectMoney && migo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["יוחנן", "שבועה", "זו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["שבועה", "זו", "תקנת", "חכמים", "היא"]) ∧
    (oathImposed true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 7 = ["לא", "אמרינן", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]) ∧
    (oathBarred s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OathOrdinanceForTheHeldGarment
