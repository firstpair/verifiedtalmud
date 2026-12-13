import VerifiedTalmud.Catalog
/-! 67a:3–4. Represent the Exodus 3 citations by verse number and each day by a list. The question introduces verse five and the revised sequence keeps three days. Compare the numbers of verse openings assigned to each day, counting even abbreviated citations. -/
namespace Talmud.AhaExodusRedistribution
open Catalog

def paragraph3 : List String := ["יומא", "קמא", "ליחרוק", "ביה", "פורתא", "ולימא", "(שמות", "ג,", "ב)", "וירא", "מלאך", "ה'", "אליו", "וגו'", "למחר", "ליחרוק", "ביה", "פורתא", "ולימא", "(שמות", "ג,", "ג)", "ויאמר", "משה", "אסורה", "נא", "ואראה", "למחר", "ליחרוק", "ביה", "פורתא", "ולימא", "(שמות", "ג,", "ד)", "וירא", "ה'", "כי", "סר", "לראות", "וגו'"]
def paragraph4 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ולימא", "(שמות", "ג,", "ה)", "ויאמר", "אל", "תקרב", "הלום", "וגו'", "אלא", "ליומא", "קמא", "לימא", "וירא", "מלאך", "ה'", "אליו", "וגו'", "ויאמר", "משה", "וגו'", "ולמחר", "לימא", "וירא", "ה'", "כי", "סר", "לראות", "ולמחר", "ויאמר", "(ה')", "אל", "תקרב", "הלום"]

def words : List String := paragraph3 ++ paragraph4
def initial : List (List Nat) := [[2],[3],[4]]
def revised : List (List Nat) := [[2,3],[4],[5]]

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 43).take 1 = ["אחא"]) else
  if p = «rav-ashi» then decide ((words.drop 47).take 1 = ["אשי"]) else
  if p = «moses» then decide ((words.drop 23).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 22).take 5 = ["ויאמר", "משה", "אסורה", "נא", "ואראה"] ∧
     (words.drop 48).take 4 = ["ולימא", "(שמות", "ג,", "ה)"] ∧
     (words.drop 53).take 3 = ["אל", "תקרב", "הלום"]) ∧
    (initial.length = revised.length ∧ revised.flatten = initial.flatten ++ [5]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 57).take 4 = ["אלא", "ליומא", "קמא", "לימא"] ∧
     (words.drop 66).take 3 = ["ויאמר", "משה", "וגו'"] ∧
     (words.drop 69).take 2 = ["ולמחר", "לימא"]) ∧
    (initial.map List.length = [1,1,1] ∧ revised.map List.length = [2,1,1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaExodusRedistribution
