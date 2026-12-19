import VerifiedTalmud.Catalog
/-! 4b:16–18. Exempt. Fat swapped. -/
namespace Talmud.CourtErrsCommunityIntent
open Catalog

def paragraph16 : List String := ["מתני׳", "הורו", "ב\"ד", "שוגגין", "ועשו", "כל", "הקהל", "שוגגין", "מביאין", "פר", "מזידין", "ועשו", "שוגגין", "מביאין", "כשבה", "ושעירה", "שוגגין", "ועשו", "מזידין", "הרי", "אלו", "פטורין:"]
def paragraph17 : List String := ["גמ׳", "שוגגין", "ועשו", "מזידין", "הרי", "אלו", "פטורין", "הא", "שוגג", "דומיא", "דמזיד", "חייב", "והיכי", "דמי", "שהורו", "בית", "דין", "שחלב", "מותר", "ונתחלף", "לו", "בשומן", "ואכלו"]
def paragraph18 : List String := ["לימא", "תפשוט", "הא", "דבעי", "רמי", "בר", "חמא", "אמר", "לך", "משום", "דתנא", "רישא", "מזידין", "ועשו", "שוגגין", "תנא", "סיפא", "שוגגין", "ועשו", "מזידין:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev exempt5075 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 49).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 16).take 6 = ["שוגגין", "ועשו", "מזידין", "הרי", "אלו", "פטורין:"]) ∧
    (exempt5075 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 36).take 8 = ["שהורו", "בית", "דין", "שחלב", "מותר", "ונתחלף", "לו", "בשומן"]) ∧
    (exempt5075 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtErrsCommunityIntent
