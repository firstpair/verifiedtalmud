import VerifiedTalmud.Catalog
/-! 73a:2–3. The first flag marks that the offering is valid, the second that it was slaughtered on Shabbat. Not for its eaters the lamb is unfit, so slaughtering it is not the Paschal mitzva and he is liable. The flags are as above. Where it is valid, he is exempt; the Gemara says the mishna lists the case only to set up the dispute of Rabbi Eliezer and Rabbi Yehoshua that follows. -/
namespace Talmud.PaschalLambNotForItsEaters
open Catalog

def paragraph2 : List String := ["שחטו", "שלא", "לאוכליו:", "פשיטא", "כיון", "דהתם", "פסול", "הכא", "חייב", "משום", "דתנא", "סיפא", "פטור", "תנא", "רישא", "חייב"]
def paragraph3 : List String := ["והא", "נמי", "פשיטא", "משום", "דהתם", "כשר", "הכא", "פטור", "אלא", "איידי", "דתנא", "שחטו", "שלא", "לשמו", "בשבת", "תנא", "נמי", "שלא", "לאוכליו", "והיא", "גופא", "למה", "לי", "משום", "דקבעי", "לאיפלוגי", "ר'", "אליעזר", "ור'", "יהושע"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableOnShabbat (validOffering : Bool) (shabbat : Bool) := !validOffering && shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 43).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 45).take 1 = ["יהושע"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 5 = ["כיון", "דהתם", "פסול", "הכא", "חייב"]) ∧
    (liableOnShabbat false true = true ∧ liableOnShabbat v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 5 = ["משום", "דהתם", "כשר", "הכא", "פטור"]) ∧
    (liableOnShabbat true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PaschalLambNotForItsEaters
