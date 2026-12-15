import VerifiedTalmud.Catalog
/-! 9b:6–7. I was with you in this enslavement and will be with you in the enslavement of the kingdoms: two enslavements, one now and one later. Moses said each trouble is enough in its time; God agreed and told him to say only “I will be has sent me”. The flags mark the present trouble and mention of the future one: only the present is mentioned. -/
namespace Talmud.IWillBeWithYouInTheseAndThose
open Catalog

def paragraph6 : List String := ["(שמות", "ג,", "יד)", "אהיה", "אשר", "אהיה", "א\"ל", "הקב\"ה", "למשה", "לך", "אמור", "להם", "לישראל", "אני", "הייתי", "עמכם", "בשעבוד", "זה", "ואני", "אהיה", "עמכם", "בשעבוד", "מלכיות"]
def paragraph7 : List String := ["אמר", "לפניו", "רבש\"ע", "דיה", "לצרה", "בשעתה", "א\"ל", "הקב\"ה", "לך", "אמור", "להם", "(שמות", "ג,", "יד)", "אהיה", "שלחני", "אליכם:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mentionFuture (presentTrouble futureTrouble : Bool) : Bool := presentTrouble && !futureTrouble
abbrev messenger : Person := «moses»
abbrev enslavements (egypt kingdoms : Nat) : Nat := egypt + kingdoms

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["למשה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 13).take 10 = ["אני", "הייתי", "עמכם", "בשעבוד", "זה", "ואני", "אהיה", "עמכם", "בשעבוד", "מלכיות"]) ∧
    (messenger = «moses» ∧ enslavements 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 26).take 3 = ["דיה", "לצרה", "בשעתה"]) ∧
    (mentionFuture true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.IWillBeWithYouInTheseAndThose
