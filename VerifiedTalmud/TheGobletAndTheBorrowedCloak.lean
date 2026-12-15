import VerifiedTalmud.Catalog
/-! 24a:2. Model Mar Zutra the Pious’s stated inference only. Use of another person’s cloak suggested disregard for property. The account reports an admission after restraint. Separate these events without treating suspicion or the admission as proof of guilt. -/
namespace Talmud.TheGobletAndTheBorrowedCloak
open Catalog

def words : List String := ["מר", "זוטרא", "חסידא", "אגניב", "ליה", "כסא", "דכספא", "מאושפיזא", "חזיא", "לההוא", "בר", "בי", "רב", "דמשי", "ידיה", "ונגיב", "בגלימא", "דחבריה", "אמר", "היינו", "האי", "דלא", "איכפת", "ליה", "אממונא", "דחבריה", "כפתיה", "ואודי"]

abbrev suspicion (missing cloak : Bool) := missing && cloak
abbrev reported (missing cloak admission : Bool) := suspicion missing cloak && admission

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-the-pious» then decide ((words.drop 0).take 3 = ["מר", "זוטרא", "חסידא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «mar-zutra-the-pious» = true ∧
     (words.drop 3).take 4 = ["אגניב", "ליה", "כסא", "דכספא"] ∧
     (words.drop 15).take 3 = ["ונגיב", "בגלימא", "דחבריה"] ∧
     (words.drop 21).take 5 = ["דלא", "איכפת", "ליה", "אממונא", "דחבריה"]) ∧
    (suspicion true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «mar-zutra-the-pious» = true ∧
     (words.drop 26).take 2 = ["כפתיה", "ואודי"]) ∧
    (suspicion true true = true ∧ reported true true false ≠ reported true true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGobletAndTheBorrowedCloak
