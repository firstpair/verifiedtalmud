import VerifiedTalmud.Catalog
/-! 118a:6–7. The flags mark a protest, its success, and a lesson of good advice. A protest that failed would not be written, unless it teaches something. It teaches good advice, to beware of the evil eye, so it is recorded although it failed. -/
namespace Talmud.NoOneWithoutAPortion
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "שמע", "מינה", "לא", "הוה", "חד", "דלא", "שקיל", "דאי", "סלקא", "דעתך", "הוה", "חד", "דלא", "שקיל", "איבעי", "ליה", "למצווח", "וכי", "תימא", "דצווח", "ואהני", "כתביה", "קרא", "דצווח", "ולא", "אהני", "לא", "כתביה", "קרא", "הא", "בני", "יוסף", "דצווחי", "ולא", "אהני", "וכתבינהו", "קרא"]
def paragraph7 : List String := ["התם", "עצה", "טובה", "קא", "משמע", "לן", "דאיבעי", "ליה", "לאיניש", "לאיזדהורי", "מעינא", "בישא", "והיינו", "דקאמר", "להו", "יהושע", "דכתיב", "(יהושע", "יז,", "טו)", "ויאמר", "אליהם", "יהושע", "אם", "עם", "רב", "אתה", "עלה", "לך", "היערה", "אמר", "להו", "לכו", "והחבאו", "עצמכם", "ביערים", "שלא", "תשלוט", "בכם", "עין", "רע"]

def words : List String := paragraph6 ++ paragraph7
abbrev recorded (protested effective goodAdvice : Bool) : Bool := protested && (effective || goodAdvice)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 6 = ["דצווח", "ולא", "אהני", "לא", "כתביה", "קרא"]) ∧
    (recorded true false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 40).take 5 = ["עצה", "טובה", "קא", "משמע", "לן"]) ∧
    (recorded true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOneWithoutAPortion
