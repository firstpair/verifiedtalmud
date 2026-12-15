import VerifiedTalmud.Catalog
/-! 18a:2–3. The first flag says the loan was witnessed, the second that a loan given before witnesses need not be repaid before witnesses. One who borrowed without witnesses is believed; the tanna avoided the witnessed case because the rule makes him believed there too. The first flag says the debt is known only from his own words, the second that witnesses establish it. His own admission makes him believed for the half he repaid. Rabbi Yehoshua is Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.RepaidLoanAndTheFathersHalfPayment
open Catalog

def paragraph2 : List String := ["וליתני", "מודה", "רבי", "יהושע", "באומר", "לחבירו", "מנה", "לויתי", "ממך", "ופרעתיו", "לך", "שהוא", "נאמן", "משום", "דקא", "בעי", "למיתני", "סיפא", "אם", "יש", "עדים", "שהוא", "לוה", "ממנו", "והוא", "אומר", "פרעתיו", "אינו", "נאמן", "והא", "קיימא", "לן", "המלוה", "את", "חבירו", "בעדים", "אינו", "צריך", "לפרעו", "בעדים"]
def paragraph3 : List String := ["וליתני", "מודה", "ר'", "יהושע", "באומר", "לחבירו", "מנה", "לאביך", "בידי", "והאכלתיו", "פרס", "שהוא", "נאמן"]

def words : List String := paragraph2 ++ paragraph3
abbrev credibleRepaid (witnessedLoan noWitnessNeeded : Bool) : Bool := !witnessedLoan || noWitnessNeeded
abbrev believedHalf (selfReported witnesses : Bool) : Bool := selfReported && !witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 11 = ["וליתני", "מודה", "רבי", "יהושע", "באומר", "לחבירו", "מנה", "לויתי", "ממך", "ופרעתיו", "לך"]) ∧
    (credibleRepaid false r = true ∧ credibleRepaid true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 46).take 5 = ["מנה", "לאביך", "בידי", "והאכלתיו", "פרס"]) ∧
    (believedHalf true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RepaidLoanAndTheFathersHalfPayment
