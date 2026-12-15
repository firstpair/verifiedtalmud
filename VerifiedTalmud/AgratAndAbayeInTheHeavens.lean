import VerifiedTalmud.Catalog
/-! 112b:17. The first flag marks the heavenly announcement to beware of Naḥmani (Abaye) and his Torah, the second the meeting. Had it not been announced, she would have endangered him. The first flag marks Abaye’s decree, the second that he is important in Heaven. If he is important there, his decree bars her from passing through settled places. -/
namespace Talmud.AgratAndAbayeInTheHeavens
open Catalog

def words : List String := ["ותו", "חדא", "זמנא", "פגעה", "ביה", "באביי", "אמרה", "ליה", "אי", "לאו", "דמכרזי", "עלך", "ברקיע", "הזהרו", "בנחמני", "ובתורתו", "הוה", "סכנתיך", "א\"ל", "אי", "חשיבנא", "ברקיע", "גוזרני", "עלייכי", "שלא", "תעבורי", "ביישוב", "לעולם", "הא", "קא", "חזינן", "דעברה", "אמרי", "הני"]

abbrev wouldHarm (announced met : Bool) : Bool := met && !announced
abbrev barred (decree important : Bool) : Bool := decree && important

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["באביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["הזהרו", "בנחמני", "ובתורתו"]) ∧
    (wouldHarm true m = false ∧ wouldHarm false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 6 = ["גוזרני", "עלייכי", "שלא", "תעבורי", "ביישוב", "לעולם"]) ∧
    (barred d true = d ∧ barred d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AgratAndAbayeInTheHeavens
