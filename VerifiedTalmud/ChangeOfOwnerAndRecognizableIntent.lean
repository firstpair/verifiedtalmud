import VerifiedTalmud.Catalog
/-! 2b:14–17. The first flag marks a change of owner, the second a meal offering. A change of sanctity still satisfies the owner; a change of owner does not. The first flag marks intent that is recognizably false, the second improper intent. The Torah disqualifies only improper intent that is not recognizable from the offering’s preparation. -/
namespace Talmud.ChangeOfOwnerAndRecognizableIntent
open Catalog

def paragraph14 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "בשינוי", "קודש", "כאן", "בשינוי", "בעלים"]
def paragraph15 : List String := ["אמר", "ליה", "אביי", "מכדי", "מחשבה", "דפסל", "רחמנא", "הקישא", "היא", "מה", "לי", "שינוי", "קודש", "מ\"ל", "שינוי", "בעלים"]
def paragraph16 : List String := ["א\"ל", "מעשיה", "מוכיחין", "דקאמר", "ר\"ש", "סברא", "היא", "דר\"ש", "דריש", "טעמא", "דקרא"]
def paragraph17 : List String := ["מחשבה", "דלא", "מינכרא", "פסל", "רחמנא", "מחשבה", "דמינכרא", "לא", "פסל", "רחמנא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev fulfillsOwner (changeOfOwner isMealOffering : Bool) : Bool := isMealOffering && !changeOfOwner
abbrev disqualifies (recognizable improper : Bool) : Bool := improper && !recognizable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 10).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["כאן", "בשינוי", "קודש", "כאן", "בשינוי", "בעלים"]) ∧
    (fulfillsOwner true m = false ∧ fulfillsOwner false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 5 = ["מחשבה", "דלא", "מינכרא", "פסל", "רחמנא"]) ∧
    (disqualifies true i = false ∧ disqualifies false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ChangeOfOwnerAndRecognizableIntent
