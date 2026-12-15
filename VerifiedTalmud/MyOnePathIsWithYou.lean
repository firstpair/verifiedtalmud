import VerifiedTalmud.Catalog
/-! 38a:1–2. The one whose path was lost can say his one path is with you in any case, a certain claim; the son of uncertain descent cannot say so. The first flag marks a certain claim, the second an owner who can deflect it. Rabbi Yirmeya (the Amora, disputing Rabbi Abba) says the Rabbis deny the claim only because the owner can say: if you keep silent, keep silent; otherwise I return the deed to its owners and you cannot litigate with them. -/
namespace Talmud.MyOnePathIsWithYou
open Catalog

def paragraph1 : List String := ["דרכי", "חד", "גבך", "הוא", "אבל", "הכא", "מי", "איכא", "למימר", "הכי"]
def paragraph2 : List String := ["ורבי", "ירמיה", "אמר", "לך", "אנא", "דאמרי", "אפי'", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "משום", "דא\"ל", "אי", "שתקת", "שתקת", "ואי", "לא", "מהדרנא", "שטרא", "למרייהו", "ולא", "מצית", "לאשתעויי", "דינא", "בהדייהו", "אבל", "הכא", "מי", "איכא", "למימר", "הכי"]

def words : List String := paragraph1 ++ paragraph2
abbrev claimHolds (certain deflectable : Bool) : Bool := certain && !deflectable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 10).take 2 = ["ורבי", "ירמיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 4 = ["דרכי", "חד", "גבך", "הוא"]) ∧
    (claimHolds true false = true ∧ claimHolds false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 32).take 3 = ["מהדרנא", "שטרא", "למרייהו"]) ∧
    (claimHolds c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MyOnePathIsWithYou
