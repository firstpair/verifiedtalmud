import VerifiedTalmud.Catalog
/-! 80a:10–11. Two things that cannot be asked, a child and one more, the Sages treat as if they could; the second flag marks that ruling. Dough in a house with chickens and impure liquids: there is a doubt only if both are present. -/
namespace Talmud.TwoThingsTreatedAsAbleToBeAsked
open Catalog

def paragraph10 : List String := ["תניא", "כותיה", "דרבי", "יוחנן", "שני", "דברים", "אין", "בהם", "דעת", "לישאל", "ועשאום", "חכמים", "כמה", "שיש", "בהם", "דעת", "לישאל", "תינוק", "ועוד", "אחרת"]
def paragraph11 : List String := ["תינוק", "הא", "דאמרן", "ועוד", "אחרת", "מאי", "היא", "עיסה", "בתוך", "הבית", "ותרנגולים", "ומשקים", "טמאים", "שם", "ונמצאו"]

def words : List String := paragraph10 ++ paragraph11
abbrev treatedAsAsking (canBeAsked sagesDeemed : Bool) := canBeAsked || sagesDeemed
abbrev isDoubt (chickens impureLiquids : Bool) := chickens && impureLiquids

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["כותיה", "דרבי", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["ועשאום", "חכמים", "כמה", "שיש", "בהם", "דעת", "לישאל"]) ∧
    (treatedAsAsking c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["עיסה", "בתוך", "הבית", "ותרנגולים", "ומשקים", "טמאים", "שם"]) ∧
    (isDoubt true l = l ∧ isDoubt false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoThingsTreatedAsAbleToBeAsked
