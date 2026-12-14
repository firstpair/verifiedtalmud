import VerifiedTalmud.Catalog
/-! 67b:3–4. The first flag marks something the pauper lacks, the second giving beyond his need to make him rich. One must supply what he lacks but need not enrich him; Hillel the Elder even ran three mil before such a man. Rav Huna: it was a litra of fowl. Rav Ashi: the place was a small village, so an animal was wasted every day for him. Either fact makes the story novel; plain meat in a city would not. -/
namespace Talmud.HillelRanThreeMil
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "די", "מחסורו", "אתה", "מצווה", "עליו", "לפרנסו", "ואי", "אתה", "מצווה", "עליו", "לעשרו", "אשר", "יחסר", "לו", "אפילו", "סוס", "לרכוב", "עליו", "ועבד", "לרוץ", "לפניו", "אמרו", "עליו", "על", "הלל", "הזקן", "שלקח", "לעני", "בן", "טובים", "אחד", "סוס", "לרכוב", "עליו", "ועבד", "לרוץ", "לפניו", "פעם", "אחת", "לא", "מצא", "עבד", "לרוץ", "לפניו", "ורץ", "לפניו", "שלשה", "מילין:"]
def paragraph4 : List String := ["תנו", "רבנן", "מעשה", "באנשי", "גליל", "העליון", "שלקחו", "לעני", "בן", "טובים", "אחד", "מציפורי", "ליטרא", "בשר", "בכל", "יום", "ליטרא", "בשר", "מאי", "רבותא", "אמר", "רב", "הונא", "ליטרא", "בשר", "משל", "עופות", "ואיבעית", "אימא", "בליטרא", "בשר", "ממש", "רב", "אשי", "אמר", "התם", "כפר", "קטן", "היה", "בכל", "יומא", "הוה", "מפסדי", "חיותא", "אמטולתיה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustProvide (lacking enrich : Bool) : Bool := lacking && !enrich
abbrev novelty (fowl smallVillage : Bool) : Bool := fowl || smallVillage

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 25).take 3 = ["על", "הלל", "הזקן"]) else
  if p = «rav-huna» then decide ((words.drop 70).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 82).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 11 = ["די", "מחסורו", "אתה", "מצווה", "עליו", "לפרנסו", "ואי", "אתה", "מצווה", "עליו", "לעשרו"]) ∧
    (mustProvide l true = false ∧ mustProvide true false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «hillel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 73).take 4 = ["ליטרא", "בשר", "משל", "עופות"]) ∧
    (novelty true false = true ∧ novelty false true = true ∧ novelty false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HillelRanThreeMil
