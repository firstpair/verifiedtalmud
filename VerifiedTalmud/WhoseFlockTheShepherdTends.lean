import VerifiedTalmud.Catalog
/-! 5b:2–3. Restrict the profession-based presumption to a shepherd tending his own animals. Assume separately established robbery is sufficient in either case. The presumption concerns conduct for another’s benefit. -/
namespace Talmud.WhoseFlockTheShepherdTends
open Catalog

def paragraph2 : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "רועה", "ואמר", "רב", "יהודה", "סתם", "רועה", "פסול"]
def paragraph3 : List String := ["לא", "קשיא", "הא", "דידיה", "הא", "דעלמא", "דאי", "לא", "תימא", "הכי", "אנן", "חיותא", "לרועה", "היכי", "מסרינן", "והא", "כתיב", "(ויקרא", "יט,", "יד)", "לפני", "עור", "לא", "תתן", "מכשול", "אלא", "חזקה", "אין", "אדם", "חוטא", "ולא", "לו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev disqualified (own proven : Bool) := own || proven

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["ואמר", "רב", "יהודה", "סתם", "רועה", "פסול"] ∧
     (words.drop 11).take 6 = ["לא", "קשיא", "הא", "דידיה", "הא", "דעלמא"]) ∧
    (disqualified o false = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 7 = ["אלא", "חזקה", "אין", "אדם", "חוטא", "ולא", "לו:"]) ∧
    (disqualified true p ≠ disqualified false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoseFlockTheShepherdTends
