import VerifiedTalmud.Catalog
/-! 5a:14–15. The witnesses testify that he ate two of the animals handed to him. Rabbi Zeira applies Rabbi Ḥiyya’s first ruling to require an oath about the rest. A true flag marks a man shown to be a robber, who is not trusted to swear. Rabbi Zeira answers that he meant the other party. -/
namespace Talmud.ShepherdDeniedAndWitnesses
open Catalog

def paragraph14 : List String := ["ההוא", "רעיא", "דהוו", "מסרי", "ליה", "כל", "יומא", "חיותא", "בסהדי", "יומא", "חד", "מסרו", "ליה", "בלא", "סהדי", "לסוף", "אמר", "להו", "לא", "היו", "דברים", "מעולם", "אתו", "סהדי", "אסהידו", "ביה", "דאכל", "תרתי", "מינייהו", "א\"ר", "זירא", "אם", "איתא", "לדר'", "חייא", "קמייתא", "משתבע", "אשארא"]
def paragraph15 : List String := ["אמר", "ליה", "אביי", "אם", "איתא", "משתבע", "והא", "גזלן", "הוא", "א\"ל", "שכנגדו", "קאמינא"]

def words : List String := paragraph14 ++ paragraph15
abbrev maySwear (robber : Bool) := !robber

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 30).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 34).take 1 = ["חייא"]) else
  false

theorem textualCase (eaten total : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 26).take 3 = ["דאכל", "תרתי", "מינייהו"]) ∧
    (eaten = 2 → eaten ≤ total → (total - eaten) + 2 = total) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 44).take 3 = ["והא", "גזלן", "הוא"]) ∧
    (maySwear r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShepherdDeniedAndWitnesses
