import VerifiedTalmud.Catalog
/-! 37a:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbrahamThreeVisitors
open Catalog

def words : List String := ["ועוד", "תניא", "שלשה", "שהיו", "מהלכין", "בדרך", "הרב", "באמצע", "גדול", "בימינו", "וקטן", "משמאלו", "וכן", "מצינו", "בשלשה", "מלאכי", "השרת", "שבאו", "אצל", "אברהם", "מיכאל", "באמצע", "גבריאל", "בימינו", "ורפאל", "בשמאלו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abraham» then atWords ["אברהם"] else
  []

theorem premise :
    witness «abraham» = [19] ∧
    atWords ["הרב", "באמצע"] = [6] ∧
    atWords ["מיכאל", "באמצע"] = [20] := by decide

theorem analysis :
    witness «abraham» = [19] ∧
    atWords ["גדול", "בימינו", "וקטן", "משמאלו"] = [8] ∧
    atWords ["גבריאל", "בימינו", "ורפאל", "בשמאלו"] = [22] := by decide

end Talmud.AbrahamThreeVisitors
