import VerifiedTalmud.Catalog
/-! 39b:4–5. The flags mark a stalk that hardens and that it is cabbage. Since it ends up hard, it is given more room, as Rabbi Yosei son of Rabbi Ḥanina says. The flags mark the stem and dryness. The stem serves fresh or dry; leaves only when fresh. -/
namespace Talmud.HardeningStalksAndDryLeaves
open Catalog

def paragraph4 : List String := ["לאו", "א\"ר", "יוסי", "בר'", "חנינא", "קלח", "של", "כרוב", "שהוקשה", "מרחיבין", "לו", "בית", "רובע", "אלמא", "כיון", "דסופו", "להקשות", "יהבינן", "ליה", "רווחא", "טפי", "ה\"נ", "ניתיב", "לה", "רווחא", "טפי", "קמ\"ל:"]
def paragraph5 : List String := ["יוצאין", "בהן", "בין", "לחין", "בין", "יבשין", "כו':", "א\"ר", "חסדא", "לא", "שנו", "אלא", "בקלח", "אבל", "בעלין", "לחין", "אין", "יבשין", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev extraSpace (hardens cabbage : Bool) : Bool := hardens && cabbage
abbrev fulfills (isStem dry : Bool) : Bool := isStem || !dry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 4 = ["יוסי", "בר'", "חנינא", "קלח"]) else
  if p = «rav-chisda» then decide ((words.drop 34).take 3 = ["א\"ר", "חסדא", "לא"]) else
  false

theorem textualCase (h c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 6 = ["קלח", "של", "כרוב", "שהוקשה", "מרחיבין", "לו"]) ∧
    (extraSpace h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 36).take 4 = ["לא", "שנו", "אלא", "בקלח"]) ∧
    (fulfills s d = false ↔ s = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.HardeningStalksAndDryLeaves
