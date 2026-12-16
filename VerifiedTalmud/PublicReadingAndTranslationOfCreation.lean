import VerifiedTalmud.Catalog
/-! 25a:18–19. The first coordinate means read aloud and the second translated. Translation without reading is the only omitted pair. The opening ruling places Creation in the first class despite the proposed concern. The middle class would omit translation. -/
namespace Talmud.PublicReadingAndTranslationOfCreation
open Catalog

def paragraph18 : List String := ["גמ׳", "תנו", "רבנן", "יש", "נקרין", "ומתרגמין", "ויש", "נקרין", "ולא", "מתרגמין", "ויש", "לא", "נקרין", "ולא", "מתרגמין", "אלו", "נקרין", "ומתרגמין:", "בל\"ת", "עק\"ן", "נשפ\"ה", "סימן:"]
def paragraph19 : List String := ["מעשה", "בראשית", "נקרא", "ומתרגם", "פשיטא", "מהו", "דתימא", "אתו", "לשיולי", "מה", "למעלה", "מה", "למטה"]

def words : List String := paragraph18 ++ paragraph19
abbrev classes141 := [(true,true),(true,false),(false,false)]

theorem textualCase (r t : Bool) :
    ((words.drop 3).take 3 = ["יש", "נקרין", "ומתרגמין"] ∧
     (words.drop 6).take 4 = ["ויש", "נקרין", "ולא", "מתרגמין"] ∧
     (words.drop 10).take 5 = ["ויש", "לא", "נקרין", "ולא", "מתרגמין"]) ∧
    (classes141.contains (r,t) = true ↔ (t = true → r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence  :
    ((words.drop 22).take 4 = ["מעשה", "בראשית", "נקרא", "ומתרגם"] ∧
     (words.drop 29).take 6 = ["אתו", "לשיולי", "מה", "למעלה", "מה", "למטה"]) ∧
    (classes141[0]? = some (true,true) ∧ classes141[1]? = some (true,false) ∧ paragraph19.take 4 = ["מעשה","בראשית","נקרא","ומתרגם"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PublicReadingAndTranslationOfCreation
