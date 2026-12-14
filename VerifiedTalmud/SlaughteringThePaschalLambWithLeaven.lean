import VerifiedTalmud.Catalog
/-! 63a:7–9. The flags say the day is the fourteenth of Nisan, the offering is the Paschal lamb, it is slaughtered for its own sake, and it is a sin offering. On the fourteenth only the Paschal lamb for its own sake makes him liable. The Paschal lamb for its own sake is then exempt and not for its own sake liable; other offerings are liable except a sin offering slaughtered not for its own sake. Rabbi Shimon ben Lakish adds in the Gemara that the leaven must belong to the one who slaughters or sprinkles. -/
namespace Talmud.SlaughteringThePaschalLambWithLeaven
open Catalog

def paragraph7 : List String := ["מתני׳", "השוחט", "את", "הפסח", "על", "החמץ", "עובר", "בלא", "תעשה", "ר'", "יהודה", "אומר", "אף", "התמיד", "רבי", "שמעון", "אומר", "הפסח", "בארבעה", "עשר", "לשמו", "חייב", "ושלא", "לשמו", "פטור", "ושאר", "כל", "הזבחים", "בין", "לשמן", "ובין", "שלא", "לשמן", "פטור"]
def paragraph8 : List String := ["ובמועד", "לשמו", "פטור", "שלא", "לשמו", "חייב", "ושאר", "כל", "הזבחים", "בין", "לשמן", "בין", "שלא", "לשמן", "חייב", "חוץ", "מן", "החטאת", "ששחטו", "שלא", "לשמה:"]
def paragraph9 : List String := ["גמ׳", "אמר", "רבי", "שמעון", "בן", "לקיש", "לעולם", "אינו", "חייב", "עד", "שיהא", "החמץ", "לשוחט", "או", "לזורק"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev liable (onFourteenth isPaschal forItsSake isSinOffering : Bool) : Bool := if onFourteenth then isPaschal && forItsSake else if isPaschal then !forItsSake else !(isSinOffering && !forItsSake)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 4 = ["ר'", "יהודה", "אומר", "אף"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 4 = ["רבי", "שמעון", "אומר", "הפסח"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 56).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 17 = ["הפסח", "בארבעה", "עשר", "לשמו", "חייב", "ושלא", "לשמו", "פטור", "ושאר", "כל", "הזבחים", "בין", "לשמן", "ובין", "שלא", "לשמן", "פטור"]) ∧
    (liable true true true false = true ∧ liable true true false false = false ∧ liable true false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 6 = ["ובמועד", "לשמו", "פטור", "שלא", "לשמו", "חייב"]) ∧
    (liable false true true false = false ∧ liable false true false false = true ∧ liable false false true false = true ∧ liable false false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteringThePaschalLambWithLeaven
