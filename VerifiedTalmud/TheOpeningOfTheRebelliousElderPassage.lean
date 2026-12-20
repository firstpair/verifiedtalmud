import VerifiedTalmud.Catalog
/-! 86b:20. Compare a collective reading with designation of a single expert in a court of at least two. Count possible addressees without assuming any particular court size. Read four glosses in order, starting with the distinguished member. The adviser is the only one between that member and the halakha. -/
namespace Talmud.TheOpeningOfTheRebelliousElderPassage
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "כי", "יפלא", "ממך", "דבר"]
def context87ap1 : List String := ["במופלא", "שבב\"ד", "הכתוב", "מדבר", "ממך", "זה", "יועץ", "וכן", "הוא", "אומר", "(נחום", "א,", "יא)", "ממך", "יצא", "חושב", "על", "ה'", "רעה", "יועץ", "בליעל", "דבר", "זו", "הלכה", "למשפט", "זה", "הדין"]


inductive Reading where
  | distinguished | counselor | halakha | judgment
  deriving DecidableEq
def interpretations := [Reading.distinguished, .counselor, .halakha, .judgment]

def inPassage (p : Person) : Bool :=
  if p = «nachum» then decide ((context87ap1.drop 10).take 3 = ["(נחום", "א,", "יא)"]) else
  false

theorem distinguishedMember (n : Nat) :
    ((context87ap1.drop 0).take 4 = ["במופלא", "שבב\"ד", "הכתוב", "מדבר"] ∧
     (words.drop 3).take 2 = ["כי", "יפלא"]) ∧
    (2 ≤ n → n - 1 > 0 ∧ n - (n - 1) = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem counselAndLaw :
    (inPassage «nachum» = true ∧
     (context87ap1.drop 4).take 3 = ["ממך", "זה", "יועץ"] ∧
     (context87ap1.drop 21).take 6 = ["דבר", "זו", "הלכה", "למשפט", "זה", "הדין"] ∧
     (words.drop 5).take 2 = ["ממך", "דבר"]) ∧
    (interpretations.drop 1 = [.counselor, .halakha, .judgment] ∧ interpretations.count .counselor = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOpeningOfTheRebelliousElderPassage
