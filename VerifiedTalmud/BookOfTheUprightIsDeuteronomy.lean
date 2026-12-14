import VerifiedTalmud.Catalog
/-! 25a:13. The flags mark that the book is Deuteronomy and that it commands doing what is upright. ר"א is read as Rabbi Elazar, the Amora, because the Gemara sets his view beside other Amoraim on the Book of the Upright and the English reads Elazar. The flags mark a bow and a sword. “His hands contend for him” hints at the bow, the weapon held with two hands. -/
namespace Talmud.BookOfTheUprightIsDeuteronomy
open Catalog

def words : List String := ["ר\"א", "אומר", "זה", "ספר", "משנה", "תורה", "ואמאי", "קרו", "ליה", "ספר", "הישר", "דכתיב", "(דברים", "ו,", "יח)", "ועשית", "הישר", "והטוב", "בעיני", "ה'", "והיכא", "רמיזא", "ידיו", "רב", "לו", "ואיזו", "היא", "מלחמה", "שצריכה", "שתי", "ידים", "הוי", "אומר", "זו", "קשת"]

abbrev calledUpright (deuteronomy saysDoUpright : Bool) : Bool := deuteronomy && saysDoUpright
abbrev needsTwoHands (bow sword : Bool) : Bool := bow && !sword

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["ר\"א", "אומר", "זה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 3 = ["ועשית", "הישר", "והטוב"]) ∧
    (calledUpright true true = true ∧ calledUpright d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 4 = ["הוי", "אומר", "זו", "קשת"]) ∧
    (needsTwoHands true false = true ∧ needsTwoHands b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BookOfTheUprightIsDeuteronomy
