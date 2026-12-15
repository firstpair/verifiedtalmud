import VerifiedTalmud.Catalog
/-! 44a:6–8. The flags mark the burning of incense in the Sanctuary and in the Holy of Holies. Rabbi Elazar, the Amora, limits the rule to incense in the Sanctuary. People leave the Sanctuary whether or not incense is burning, but leave the area between the Hall and the altar only while it burns. Rabbi Yosei is taken as Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.IncenseOfTheSanctuaryOnly
open Catalog

def paragraph6 : List String := ["תנן", "התם", "פורשין", "מבין", "האולם", "ולמזבח", "בשעת", "הקטרה", "א\"ר", "אלעזר", "לא", "שנו", "אלא", "בשעת", "הקטרה", "דהיכל", "אבל", "בשעת", "הקטרה", "דלפני", "לפנים", "מהיכל", "פרשי", "מבין", "האולם", "ולמזבח", "לא", "פרשי"]
def paragraph7 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי", "ר'", "יוסי", "אומר", "כשם", "שפורשין", "מבין", "האולם", "ולמזבח", "בשעת", "הקטרה", "כך", "פורשין", "בשעת", "מתן", "פר", "כהן", "משיח", "ופר", "העלם", "דבר", "של", "ציבור", "ושעירי", "עבודת", "כוכבים"]
def paragraph8 : List String := ["הא", "מה", "מעלה", "יש", "בין", "ההיכל", "לבין", "האולם", "ולמזבח", "אלא", "שבהיכל", "פורשין", "בין", "בשעת", "הקטרה", "ובין", "שלא", "בשעת", "הקטרה", "ומבין", "האולם", "ולמזבח", "אין", "פורשין", "אלא", "בשעת", "הקטרה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev withdrawFromHallArea (incenseInSanctuary incenseInner : Bool) : Bool := incenseInSanctuary
abbrev withdrawFromSanctuary (incenseTime : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 1 = ["אלעזר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 1 = ["יוסי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 6 = ["לא", "שנו", "אלא", "בשעת", "הקטרה", "דהיכל"]) ∧
    (withdrawFromHallArea true i = true ∧ withdrawFromHallArea false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 80).take 8 = ["ומבין", "האולם", "ולמזבח", "אין", "פורשין", "אלא", "בשעת", "הקטרה"]) ∧
    (withdrawFromSanctuary t = true ∧ withdrawFromHallArea false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IncenseOfTheSanctuaryOnly
