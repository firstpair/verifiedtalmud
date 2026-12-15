import VerifiedTalmud.Catalog
/-! 82a:1–2. Rav forgot what he had learned on the case where zealots did not strike the sinner; the verse of Malachi was read to Rav Kahana in a dream, and Rav Kahana is left unnamed under the project’s rule for plain Rav Kahana. Dealing treacherously is idol worship, abomination is male intercourse, profaning the sacred is a prostitute, and marrying the daughter of a foreign god is intercourse with a gentile woman. -/
namespace Talmud.RavForgotTheZealotRuling
open Catalog

def paragraph1 : List String := ["לא", "פגעו", "בו", "קנאין", "מהו", "אינשייה", "רב", "לגמריה", "אקריוהו", "לרב", "כהנא", "בחלמיה", "(מלאכי", "ב,", "יא)", "בגדה", "יהודה", "ותועבה", "נעשתה", "בישראל", "ובירושלים", "כי", "חלל", "יהודה", "קדש", "ה'", "אשר", "אהב", "ובעל", "בת", "אל", "נכר", "אתא", "א\"ל", "הכי", "אקריון"]
def paragraph2 : List String := ["אדכריה", "רב", "לגמריה", "בגדה", "יהודה", "זו", "עבודת", "כוכבים", "וכן", "הוא", "אומר", "(ירמיהו", "ג,", "כ)", "[כן]", "בגדתם", "בי", "בית", "ישראל", "נאום", "ה'", "ותועבה", "נעשתה", "בישראל", "ובירושלים", "זה", "משכב", "זכור", "וכן", "הוא", "אומר", "(ויקרא", "יח,", "כב)", "ואת", "זכר", "לא", "תשכב", "משכבי", "אשה", "תועבה", "היא", "כי", "חלל", "יהודה", "קדש", "ה'", "זו", "זונה", "וכן", "הוא", "אומר", "(דברים", "כג,", "יח)", "לא", "(יהיה", "קדש)", "ובעל", "בת", "אל", "נכר", "זה", "הבא", "על", "הכותית"]

def words : List String := paragraph1 ++ paragraph2
abbrev forgot (p : Person) : Bool := decide (p = «rav»)
abbrev clauses : List String := ["idol worship", "male intercourse", "a prostitute", "intercourse with a gentile woman"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אינשייה", "רב", "לגמריה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 5).take 3 = ["אינשייה", "רב", "לגמריה"]) ∧
    (∀ p : Person, forgot p = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 94).take 8 = ["ובעל", "בת", "אל", "נכר", "זה", "הבא", "על", "הכותית"]) ∧
    (clauses.length = 4 ∧ clauses.getLast? = some "intercourse with a gentile woman") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavForgotTheZealotRuling
