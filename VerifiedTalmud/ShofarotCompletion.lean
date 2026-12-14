import VerifiedTalmud.Catalog
/-! 32b:12–14. The first flag selects Rabbi Yose’s view over Rabbi Yehuda’s, who omits the verse entirely. The second marks the Shofarot section. On the revised reading Rabbi Yose prefers concluding with the Torah and accepts a conclusion from the Prophets after the fact. -/
namespace Talmud.ShofarotCompletion
open Catalog

def paragraph12 : List String := ["תרועה", "שאין", "עמה", "לא", "כלום", "כגון", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "אומרה", "עם", "השופרות", "דברי", "רבי", "יוסי", "רבי", "יהודה", "אומר", "אינו", "אומרה", "כל", "עיקר:"]
def paragraph13 : List String := ["מתחיל", "בתורה", "ומשלים", "בנביא", "רבי", "יוסי", "אומר", "אם", "השלים", "בתורה", "יצא:", "אם", "השלים", "דיעבד", "אין", "לכתחילה", "לא", "והתניא", "ר'", "יוסי", "אומר", "המשלים", "בתורה", "ה\"ז", "משובח", "אימא", "משלים"]
def paragraph14 : List String := ["והא", "אם", "השלים", "קתני", "דיעבד", "אין", "לכתחילה", "לא", "הכי", "קאמר", "מתחיל", "בתורה", "ומשלים", "בנביא", "ר'", "יוסי", "אומר", "משלים", "בתורה", "ואם", "השלים", "בנביא", "יצא", "תניא", "נמי", "הכי", "אמר", "רבי", "אלעזר", "ברבי", "יוסי", "וותיקין", "היו", "משלימין", "אותה", "בתורה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev said (yoseView withShofarot : Bool) := yoseView && withShofarot
abbrev praised (endsTorah : Bool) := endsTorah
abbrev valid (_endsTorah : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 81).take 3 = ["אלעזר", "ברבי", "יוסי"]) else
  false

theorem textualCase (v s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 13).take 6 = ["אומרה", "עם", "השופרות", "דברי", "רבי", "יוסי"]) ∧
    (said v s = true ↔ v = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 84).take 5 = ["וותיקין", "היו", "משלימין", "אותה", "בתורה"]) ∧
    ((praised e = true ∨ e = false) ∧ valid e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ShofarotCompletion
