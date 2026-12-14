import VerifiedTalmud.Catalog
/-! 36b:10–11. The flags mark similarity to the one addressed and a blemish in him. A verse proves it only if the similarity is not explained by the Divine Presence. Rav Naḥman bar Yitzḥak’s verse concerns ordinary judges. -/
namespace Talmud.JudgesSimilarToMoses
open Catalog

def paragraph10 : List String := ["ודילמא", "מום", "ממש", "אמר", "רב", "אחא", "בר", "יעקב", "אמר", "קרא", "(במדבר", "יא,", "טז)", "והתיצבו", "שם", "עמך", "עמך", "בדומין", "לך"]
def paragraph11 : List String := ["ודילמא", "התם", "משום", "שכינה", "אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "קרא", "(שמות", "יח,", "כב)", "ונשאו", "אתך", "אתך", "בדומין", "לך", "ליהוי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev unblemished (similarToMoses mosesBlemished : Bool) := similarToMoses && !mosesBlemished
abbrev proves (similarityRequired dueToPresence : Bool) := similarityRequired && !dueToPresence

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 3).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 24).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 3 = ["עמך", "בדומין", "לך"]) ∧
    (unblemished s m = true ↔ (s = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 4 = ["ודילמא", "התם", "משום", "שכינה"] ∧
     (words.drop 36).take 4 = ["אתך", "בדומין", "לך", "ליהוי:"]) ∧
    (proves s p = true ↔ (s = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.JudgesSimilarToMoses
