import VerifiedTalmud.Catalog
/-! 12a:16–18. The teaching of Rabba bar Rav Huna and of the school of Rabbi Yishmael allows it only for a father who incites to idolatry. The school is linked to Rabbi Yishmael ben Elisha. The first flag marks the killer’s own son and the second his grandson. The suggestion that the baraitot follow Rabbi Yosei HaGelili and Rabbi Akiva is rejected. -/
namespace Talmud.SonAsBloodRedeemer
open Catalog

def paragraph16 : List String := ["תני", "חדא", "אב", "שהרג", "בנו", "נעשה", "לו", "גואל", "הדם", "ותניא", "אידך", "אין", "בנו", "נעשה", "לו", "גואל", "הדם", "לימא", "הא", "רבי", "יוסי", "הגלילי", "והא", "ר\"ע"]
def paragraph17 : List String := ["ותסברא", "בין", "למ\"ד", "מצוה", "בין", "למ\"ד", "רשות", "מי", "שרי", "והאמר", "רבה", "בר", "רב", "הונא", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "לכל", "אין", "הבן", "נעשה", "שליח", "לאביו", "להכותו", "ולקללתו", "חוץ", "ממסית", "שהרי", "אמרה", "תורה", "(דברים", "יג,", "ט)", "לא", "תחמול", "ולא", "תכסה", "עליו"]
def paragraph18 : List String := ["אלא", "לא", "קשיא", "הא", "בבנו", "והא", "בבן", "בנו:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev sonActs (courtSends fatherIncites : Bool) := courtSends && fatherIncites
abbrev redeemer (isSon isGrandson : Bool) := isGrandson && !isSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 20).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 34).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 42).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 44).take 9 = ["אין", "הבן", "נעשה", "שליח", "לאביו", "להכותו", "ולקללתו", "חוץ", "ממסית"]) ∧
    (sonActs true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 67).take 4 = ["הא", "בבנו", "והא", "בבן"]) ∧
    (redeemer true false = false ∧ redeemer false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonAsBloodRedeemer
