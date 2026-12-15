import VerifiedTalmud.Catalog
/-! 20a:17. He was the son of Rabbi Ḥiyya’s brother and also the son of his sister. The first flag says he is the brother’s son, the second the sister’s son; he is a double nephew only with both. “Is Abba alive?”, a question about Rav’s father, Rabbi Ḥiyya’s half brother. The first flag says the question concerns the father, the second that the father is Rabbi Ḥiyya’s brother, so the news would bear on Rabbi Ḥiyya’s own mourning. The English names the speaker as Rabbi Ḥiyya; the Hebrew leaves him implicit. -/
namespace Talmud.RavDoubleNephewOfRabbiHiyya
open Catalog

def words : List String := ["איני", "והא", "רב", "בר", "אחוה", "דרבי", "חייא", "דהוא", "בר", "אחתיה", "דר'", "חייא", "כי", "סליק", "להתם", "אמר", "ליה", "אבא", "קיים"]

abbrev doubleNephew (brothersSon sistersSon : Bool) : Bool := brothersSon && sistersSon
abbrev askedOfKin (askedAboutFather fatherIsBrother : Bool) : Bool := askedAboutFather && fatherIsBrother

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["והא", "רב", "בר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 3 = ["אחוה", "דרבי", "חייא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 10 = ["רב", "בר", "אחוה", "דרבי", "חייא", "דהוא", "בר", "אחתיה", "דר'", "חייא"]) ∧
    (doubleNephew true true = true ∧ doubleNephew b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 4 = ["אמר", "ליה", "אבא", "קיים"]) ∧
    (askedOfKin true true = true ∧ askedOfKin a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavDoubleNephewOfRabbiHiyya
