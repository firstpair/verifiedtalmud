import VerifiedTalmud.Catalog
/-! 78a:18–19. The flags mark a convert and Rabbi Yehuda’s view. On his view a convert also disqualifies by his intercourse, so the refutation fails. Her age is given in whole years and extra days. Below three years and a day she is fit. Rabbi Eliezer ben Yaakov, also named in the paragraph, is not linked: the catalog has two entries for him. -/
namespace Talmud.ConvertGirlUnderThreeYears
open Catalog

def paragraph18 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "פוסלים", "בביאתם", "ורבי", "יהודה", "גר", "נמי", "פוסל", "בביאתו", "ומייתי", "לה", "במה", "הצד", "מהאי", "דינא"]
def paragraph19 : List String := ["ר'", "אליעזר", "בן", "יעקב", "אומר", "גר", "תניא", "רבי", "שמעון", "בן", "יוחי", "אומר", "גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "כשרה", "לכהונה", "שנאמר", "(במדבר", "לא,", "יח)", "וכל", "הטף", "בנשים", "החיו", "לכם", "והלא", "פינחס", "היה", "עמהם", "ורבנן", "החיו", "לכם", "לעבדים", "ולשפחות"]

def words : List String := paragraph18 ++ paragraph19
abbrev disqualifies (convert yehudaView : Bool) : Bool := convert && yehudaView
abbrev fitAge (years days : Nat) : Bool := decide (years < 3 ∨ (years = 3 ∧ days = 0))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 4 = ["ורבי", "יהודה", "גר", "נמי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 5 = ["רבי", "שמעון", "בן", "יוחי", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["גר", "נמי", "פוסל", "בביאתו"]) ∧
    (disqualifies true b = b ∧ disqualifies false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 9 = ["גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "כשרה", "לכהונה"]) ∧
    (fitAge 2 200 = true ∧ fitAge 3 0 = true ∧ fitAge 3 1 = false ∧ fitAge 4 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertGirlUnderThreeYears
