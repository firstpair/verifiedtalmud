import VerifiedTalmud.Catalog
/-! 25a:9–11. The first flag says a gestational sac with skin was expelled, the second that its fluid is clear. Following his verse, God makes skin only for one already formed, so the skin alone decides, whatever the fluid. A verse is needed only for what reasoning does not already show. The first flag says the dispute concerns clear fluid, the second that the ruling is evident by reasoning, as it would be for turbid fluid. -/
namespace Talmud.SkinMarksTheFormedFetus
open Catalog

def paragraph9 : List String := ["מיתיבי", "את", "זו", "דרש", "ר'", "יהושע", "בן", "חנניא", "(בראשית", "ג,", "כא)", "ויעש", "ה'", "אלהים", "לאדם", "ולאשתו", "כתנות", "עור", "וילבישם", "מלמד", "שאין", "הקב\"ה", "עושה", "עור", "לאדם", "אלא", "א\"כ", "נוצר"]
def paragraph10 : List String := ["אלמא", "בעור", "תליא", "מילתא", "לא", "שנא", "עכור", "ול\"ש", "צלול"]
def paragraph11 : List String := ["אי", "אמרת", "בשלמא", "בצלול", "מחלוקת", "היינו", "דאיצטריך", "קרא", "אלא", "אי", "אמרת", "בעכור", "מחלוקת", "למה", "לי", "קרא", "סברא", "בעלמא", "הוא", "אלא", "שמע", "מינה", "בצלול", "מחלוקת", "שמע", "מינה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev formed (skin fluidClear : Bool) : Bool := skin
abbrev verseNeeded (disputeOverClear evident : Bool) : Bool := disputeOverClear && !evident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "חנניא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 28).take 4 = ["אלמא", "בעור", "תליא", "מילתא"]) ∧
    (formed true c = true ∧ formed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 45).take 11 = ["אלא", "אי", "אמרת", "בעכור", "מחלוקת", "למה", "לי", "קרא", "סברא", "בעלמא", "הוא"]) ∧
    (verseNeeded true false = true ∧ verseNeeded d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SkinMarksTheFormedFetus
