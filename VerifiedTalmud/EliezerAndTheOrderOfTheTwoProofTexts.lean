import VerifiedTalmud.Catalog
/-! 98a:2. Both responses have a seven-word opening with only the speaker’s name changed. The anonymous lexical frame occurs exactly twice before the citations from Jeremiah and Daniel. Compare the two-word name after the report of silence with both speakers in the opening frames. It matches the first and differs from the second. Silence alone is not coded as assent. -/
namespace Talmud.EliezerAndTheOrderOfTheTwoProofTexts
open Catalog

def words : List String := ["אמר", "לו", "רבי", "אליעזר", "והלא", "כבר", "נאמר", "(ירמיהו", "ד,", "א)", "אם", "תשוב", "ישראל", "נאום", "ה'", "אלי", "תשוב", "אמר", "לו", "רבי", "יהושע", "והלא", "כבר", "נאמר", "(דניאל", "יב,", "ז)", "ואשמע", "את", "האיש", "לבוש", "הבדים", "אשר", "ממעל", "למימי", "היאור", "וירם", "ימינו", "ושמאלו", "אל", "השמים", "וישבע", "בחי", "העולם", "כי", "למועד", "מועדים", "וחצי", "וככלות", "נפץ", "יד", "עם", "קדש", "תכלינה", "כל", "אלה", "וגו'", "ושתק", "רבי", "אליעזר"]

def turns := (List.range words.length).filter fun i => (words.drop i).take 3 == words.take 3
def second := 17

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 7 = ["אמר", "לו", "רבי", "אליעזר", "והלא", "כבר", "נאמר"] ∧
     (words.drop 17).take 7 = ["אמר", "לו", "רבי", "יהושע", "והלא", "כבר", "נאמר"]) ∧
    (turns = [0,second] ∧ words[3]? ≠ words[second+3]? ∧ (words.drop 4).take 3 = (words.drop (second+4)).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 44).take 4 = ["כי", "למועד", "מועדים", "וחצי"] ∧
     (words.drop 57).take 3 = ["ושתק", "רבי", "אליעזר"]) ∧
    (words.drop (words.length-2) = (words.drop 2).take 2 ∧ words.drop (words.length-2) ≠ (words.drop (second+2)).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAndTheOrderOfTheTwoProofTexts
