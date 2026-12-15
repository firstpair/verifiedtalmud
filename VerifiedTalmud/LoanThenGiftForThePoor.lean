import VerifiedTalmud.Catalog
/-! 67b:10–11. The first flag says the view is Rabbi Yehuda’s, the second that the man has money. He gives to him as a gift and collects after his death; the poor man without money is helped by everyone. If he has money and will not support himself, they do not attend to him; the doubled verb is ordinary speech. -/
namespace Talmud.LoanThenGiftForThePoor
open Catalog

def paragraph10 : List String := ["ת\"ר", "(דברים", "טו,", "ח)", "העבט", "זה", "שאין", "לו", "ואינו", "רוצה", "להתפרנס", "שנותנים", "לו", "לשום", "הלואה", "וחוזרין", "ונותנין", "לו", "לשום", "מתנה", "תעביטנו", "זה", "שיש", "לו", "ואינו", "רוצה", "להתפרנס", "שנותנין", "לו", "לשום", "מתנה", "וחוזרין", "ונפרעין", "הימנו", "לאחר", "מיתה", "דברי", "ר'", "יהודה"]
def paragraph11 : List String := ["וחכ\"א", "יש", "לו", "ואינו", "רוצה", "להתפרנס", "אין", "נזקקין", "לו", "ואלא", "מה", "אני", "מקיים", "תעביטנו", "דברה", "תורה", "כלשון", "בני", "אדם"]

def words : List String := paragraph10 ++ paragraph11
abbrev helped (yehuda hasMoney : Bool) : Bool := yehuda || !hasMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 5 = ["וחוזרין", "ונפרעין", "הימנו", "לאחר", "מיתה"]) ∧
    (helped true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 3 = ["אין", "נזקקין", "לו"]) ∧
    (helped false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LoanThenGiftForThePoor
