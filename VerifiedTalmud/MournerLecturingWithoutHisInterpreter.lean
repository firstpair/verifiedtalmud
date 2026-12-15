import VerifiedTalmud.Catalog
/-! 21a:8–9. The first flag says the public needs him, the second that he sets up his own interpreter. Rabbi Ḥanina allowed Rabba bar bar Ḥana to lecture; Rav added: provided he does not set up an interpreter. The Rabbi Ḥanina of this paragraph is left unnamed. The first flag says he whispered to his colleague, the second that the colleague passed it to the interpreter. He whispered to Rabbi Ḥananya ben Akavya, who told the interpreter, who announced it to the public. -/
namespace Talmud.MournerLecturingWithoutHisInterpreter
open Catalog

def paragraph8 : List String := ["רבה", "בר", "בר", "חנה", "איתרעא", "ביה", "מילתא", "סבר", "דלא", "למיפק", "לפירקא", "א\"ל", "ר'", "חנינא", "אם", "היו", "רבים", "צריכין", "לו", "אינו", "נמנע", "סבר", "לאוקמי", "אמורא", "עליה", "א\"ל", "רב", "תניא", "ובלבד", "שלא", "יעמיד", "תורגמן"]
def paragraph9 : List String := ["ואלא", "היכי", "עביד", "כי", "הא", "דתניא", "מעשה", "ומת", "בנו", "של", "ר'", "יהודה", "בר", "אילעאי", "ונכנס", "לבית", "המדרש", "ונכנס", "ר'", "חנניה", "בן", "עקביא", "וישב", "בצדו", "ולחש", "הוא", "לר'", "חנניה", "בן", "עקביא", "ור'", "חנניה", "בן", "עקביא", "לתורגמן", "ותורגמן", "השמיע", "לרבים"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowed (publicNeeds ownInterpreter : Bool) : Bool := publicNeeds && !ownInterpreter
abbrev relayed (toColleague colleagueToInterpreter : Bool) : Bool := toColleague && colleagueToInterpreter

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav» then decide ((words.drop 26).take 2 = ["רב", "תניא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 3 = ["יהודה", "בר", "אילעאי"]) else
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 51).take 3 = ["חנניה", "בן", "עקביא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 28).take 4 = ["ובלבד", "שלא", "יעמיד", "תורגמן"]) ∧
    (allowed p true = false ∧ allowed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 67).take 3 = ["ותורגמן", "השמיע", "לרבים"]) ∧
    (relayed true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MournerLecturingWithoutHisInterpreter
