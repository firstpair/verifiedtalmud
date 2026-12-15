import VerifiedTalmud.Catalog
/-! 5a:6–7. Had our ancestors not sinned we would not have come into the world; read literally, birth depends on the sin. ר"ל is Reish Lakish (Rabbi Shimon ben Lakish). No: at Sinai they were told “return to your tents”, to marital joy, so children would be born either way; the second flag marks that permission, which defeats the literal reading. -/
namespace Talmud.BornBecauseTheySinned
open Catalog

def paragraph6 : List String := ["אמר", "ר\"ל", "בואו", "ונחזיק", "טובה", "לאבותינו", "שאלמלא", "הן", "לא", "חטאו", "אנו", "לא", "באנו", "לעולם", "שנאמר", "(תהלים", "פב,", "ו)", "אני", "אמרתי", "אלהים", "אתם", "ובני", "עליון", "כלכם", "חבלתם", "מעשיכם", "אכן", "כאדם", "תמותון", "וגו'"]
def paragraph7 : List String := ["למימרא", "דאי", "לא", "חטאו", "לא", "הוו", "מולדו", "והכתיב", "(בראשית", "ט,", "ז)", "ואתם", "פרו", "ורבו", "עד", "סיני", "בסיני", "נמי", "כתיב", "(דברים", "ה,", "כז)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "לשמחת", "עונה"]

def words : List String := paragraph6 ++ paragraph7
abbrev born (sinned tentsReopened : Bool) : Bool := sinned || tentsReopened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 8 = ["שאלמלא", "הן", "לא", "חטאו", "אנו", "לא", "באנו", "לעולם"]) ∧
    (born true t = true ∧ born false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 56).take 5 = ["שובו", "לכם", "לאהליכם", "לשמחת", "עונה"]) ∧
    (born s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BornBecauseTheySinned
