import VerifiedTalmud.Catalog
/-! 50b:10–11. The first flag marks that he specified the four cubits he fixed. The second marks that they lie within the limit. The Shabbat limit is two thousand cubits. -/
namespace Talmud.FourCubitsBeyondTheLimit
open Catalog

def paragraph10 : List String := ["בד\"א", "כשסיים", "ד\"א", "שקבע", "אבל", "לא", "סיים", "ד\"א", "שקבע", "לא", "יזוז", "ממקומו"]
def paragraph11 : List String := ["לימא", "תיהוי", "תיובתיה", "דשמואל", "אמר", "לך", "שמואל", "הכא", "במאי", "עסקינן", "כגון", "דאיכא", "ממקום", "רגליו", "ועד", "עיקרו", "תרי", "אלפי", "וארבע", "גרמידי", "דאי", "מוקמית", "ליה", "באידך", "גיסא", "דאילן", "קם", "ליה", "לבר", "מתחומא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayWalk (specified withinLimit : Bool) := specified && withinLimit

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 3 = ["אמר", "לך", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["לא", "יזוז", "ממקומו"]) ∧
    (mayWalk s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (limit dist : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 4 = ["תרי", "אלפי", "וארבע", "גרמידי"]) ∧
    (limit = 2000 → dist = limit + 4 → limit < dist ∧ dist - limit = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourCubitsBeyondTheLimit
