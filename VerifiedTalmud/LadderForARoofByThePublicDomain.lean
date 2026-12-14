import VerifiedTalmud.Catalog
/-! 85a:3–4. The first flag marks a fixed ladder, the second a roof next to the public domain. Such a roof is permitted only with a fixed ladder. The first flag marks that a resident extended a ledge, the second that one may forbid the other through the air. Without a ledge he may not draw water. -/
namespace Talmud.LadderForARoofByThePublicDomain
open Catalog

def paragraph3 : List String := ["ודשמואל", "מהיכא", "אילימא", "מהא", "דאמר", "רב", "נחמן", "אמר", "שמואל", "גג", "הסמוך", "לרשות", "הרבים", "צריך", "סולם", "קבוע", "להתירו", "דילמא", "כדרב", "פפא"]
def paragraph4 : List String := ["אלא", "מהא", "זה", "מוציא", "זיז", "כל", "שהוא", "וממלא", "וזה", "מוציא", "זיז", "כל", "שהוא", "וממלא", "טעמא", "דאפיק", "הא", "לא", "אפיק", "אמרינן", "אדם", "אוסר", "על", "חבירו", "דרך", "אויר"]

def words : List String := paragraph3 ++ paragraph4
abbrev permitted (fixedLadder nearPublic : Bool) : Bool := fixedLadder || !nearPublic
abbrev mayDraw (extended airForbids : Bool) : Bool := extended || !airForbids

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 5 = ["דאמר", "רב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ודשמואל", "מהיכא"]) else
  if p = «rav-pappa» then decide ((words.drop 18).take 2 = ["כדרב", "פפא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["צריך", "סולם", "קבוע", "להתירו"]) ∧
    (permitted l true = l ∧ permitted l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 40).take 6 = ["אדם", "אוסר", "על", "חבירו", "דרך", "אויר"]) ∧
    (mayDraw true a = true ∧ mayDraw false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LadderForARoofByThePublicDomain
