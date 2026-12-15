import VerifiedTalmud.Catalog
/-! 10b:1–2. The first flag marks a bathhouse, the second a place that is disgusting. A lavatory is disgusting by its name; neither place permits a greeting. The flags are as before. Shalom is a name of God (Judges 6:24), so it is not said in a bathhouse. Rav Hamnuna, who reports in Ulla’s name, is left unnamed because the catalog has two indistinct entries. -/
namespace Talmud.NoGreetingInTheBathhouse
open Catalog

def paragraph1 : List String := ["שאני", "בית", "הכסא", "דמאיס:"]
def paragraph2 : List String := ["אין", "שם", "שאילת", "שלום", "מסייע", "ליה", "לרב", "המנונא", "משמיה", "דעולא", "דאמר", "אסור", "לאדם", "שיתן", "שלום", "לחבירו", "בבית", "המרחץ", "משום", "שנאמר", "(שופטים", "ו,", "כד)", "ויקרא", "לו", "ה'", "שלום"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayGreet (inBathhouse disgusting : Bool) : Bool := !inBathhouse && !disgusting

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 12).take 2 = ["משמיה", "דעולא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["שאני", "בית", "הכסא"]) ∧
    (mayGreet b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 15).take 7 = ["אסור", "לאדם", "שיתן", "שלום", "לחבירו", "בבית", "המרחץ"]) ∧
    (mayGreet true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoGreetingInTheBathhouse
