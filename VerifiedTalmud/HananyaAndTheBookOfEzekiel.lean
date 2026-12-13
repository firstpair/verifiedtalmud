import VerifiedTalmud.Catalog
/-! 13b:8. Rav Yehuda reports Rav’s praise of Ḥananya. In a model of the stated counterfactual, resolving the apparent contradiction changes whether the book would be set aside exactly when a conflict was perceived. Rav’s account gives the supply of oil but no rate of use. Even assuming that all three hundred jars were used up, one jar a day would last twice as long as two jars a day. These illustrative rates give different durations for the same supply. -/
namespace Talmud.HananyaAndTheBookOfEzekiel
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "ברם", "זכור", "אותו", "האיש", "לטוב", "וחנניה", "בן", "חזקיה", "שמו", "שאלמלא", "הוא", "נגנז", "ספר", "יחזקאל", "שהיו", "דבריו", "סותרין", "דברי", "תורה", "מה", "עשה", "העלו", "לו", "ג'", "מאות", "גרבי", "שמן", "וישב", "בעלייה", "ודרשן:"]

def shelved (conflict resolved : Bool) := conflict && !resolved

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «hananyah-b-hizkiyah-b-garon» then decide ((words.drop 10).take 3 = ["וחנניה", "בן", "חזקיה"]) else
  if p = «ezekiel» then decide ((words.drop 18).take 1 = ["יחזקאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 14).take 5 = ["שאלמלא", "הוא", "נגנז", "ספר", "יחזקאל"] ∧
     (words.drop 19).take 5 = ["שהיו", "דבריו", "סותרין", "דברי", "תורה"] ∧
     (words.drop 32).take 3 = ["וישב", "בעלייה", "ודרשן:"]) ∧
    (shelved c false ≠ shelved c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 26).take 6 = ["העלו", "לו", "ג'", "מאות", "גרבי", "שמן"] ∧
     (words.drop 32).take 3 = ["וישב", "בעלייה", "ודרשן:"]) ∧
    (a * 1 = 300 → b * 2 = 300 → a = 2 * b ∧ a ≠ b ∧ b = 150) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HananyaAndTheBookOfEzekiel
