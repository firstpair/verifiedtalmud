import VerifiedTalmud.Catalog
/-! 47a:1–3. One who sells himself to gentiles is not redeemed, yet his children are redeemed lest they go astray; all the more is he redeemed where he is in danger of death. The first flag says he sold himself, the second that his life is in danger. Eating forbidden meat could be for appetite, but he leaves permitted food before him and eats the forbidden: that marks an apostate. The first flag says he eats forbidden food, the second that he chooses it over permitted food. -/
namespace Talmud.ApostateRedemptionRabbiAmi
open Catalog

def paragraph1 : List String := ["פירקן", "אמר", "ליה", "תנן", "המוכר", "עצמו", "ואת", "בניו", "לעובדי", "כוכבים", "אין", "פודין", "אותו", "אבל", "פודין", "את", "הבנים", "משום", "קלקולא", "וכ\"ש", "הכא", "דאיכא", "קטלא"]
def paragraph2 : List String := ["אמרו", "לי'", "רבנן", "לר'", "אמי", "האי", "ישראל", "מומר", "הוא", "דקא", "חזו", "ליה", "דקאכיל", "נבילות", "וטריפות", "אמר", "להו", "אימא", "לתיאבון", "הוא", "דקאכיל"]
def paragraph3 : List String := ["אמרו", "ליה", "והא", "זמנין", "דאיכא", "היתירא", "ואיסורא", "קמיה", "ושביק", "היתירא", "ואכיל", "איסורא", "א\"ל", "זיל", "לא", "קא", "שבקי", "לי", "דאפרקינך:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev redeemed (soldHimself lifeDanger : Bool) : Bool := !soldHimself || lifeDanger
abbrev apostate (eatsForbidden prefersForbidden : Bool) : Bool := eatsForbidden && prefersForbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 26).take 3 = ["לר'", "אמי", "האי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 6 = ["אבל", "פודין", "את", "הבנים", "משום", "קלקולא"]) ∧
    (redeemed true false = false ∧ redeemed true true = true ∧ redeemed false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 52).take 4 = ["ושביק", "היתירא", "ואכיל", "איסורא"]) ∧
    (apostate true true = true ∧ apostate true false = false ∧ apostate false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ApostateRedemptionRabbiAmi
