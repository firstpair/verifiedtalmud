import VerifiedTalmud.Catalog
/-! 100b:7–8. A true flag records that Rabbi taught the same idea, which removes the objection. A true flag marks a thin beard, called shrewd; the thick beard is its opposite in the saying. -/
namespace Talmud.FriendsAndBeards
open Catalog

def paragraph7 : List String := ["ואלא", "משום", "דכתיב", "מנע", "רבים", "מתוך", "ביתך", "ולא", "הכל", "תביא", "אל", "ביתך", "והא", "רבי", "נמי", "אמרה", "דתניא", "רבי", "אומר", "לעולם", "לא", "ירבה", "אדם", "רעים", "בתוך", "ביתו", "שנאמר", "(משלי", "יח,", "כד)", "איש", "רעים", "להתרועע"]
def paragraph8 : List String := ["אלא", "משום", "דכתיב", "זלדקן", "קורטמן", "עבדקן", "סכסן", "דנפח", "בכסיה", "לא", "צחי", "אמר", "במאי", "איכול", "לחמא", "לחמא", "סב", "מיניה", "מאן", "דאית", "ליה", "מעברתא", "בדיקני'", "כולי", "עלמא", "לא", "יכלי", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev objectionable (alsoTaughtByRabbi : Bool) := !alsoTaughtByRabbi
abbrev shrewd (thinBeard : Bool) := thinBeard

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 3 = ["רבי", "אומר", "לעולם"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 7 = ["לעולם", "לא", "ירבה", "אדם", "רעים", "בתוך", "ביתו"]) ∧
    (objectionable true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 4 = ["זלדקן", "קורטמן", "עבדקן", "סכסן"]) ∧
    (shrewd t ≠ shrewd (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FriendsAndBeards
