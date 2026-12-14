import VerifiedTalmud.Catalog
/-! 19a:2–3. Count Rabbi Meir, Rabbi Yehuda and Rabbi Yosei as one position each. Position 3 is Rabbi Yosei’s, writing and selling as usual for a livelihood; position 1 is Rabbi Meir’s, which allows writing only for oneself. The ruling is attributed to Rav or, in another version, to Rabba bar bar Ḥana. -/
namespace Talmud.WritingTefillinOnTheFestivalWeek
open Catalog

def paragraph2 : List String := ["גמ׳", "ת\"ר", "כותב", "אדם", "תפילין", "ומזוזות", "לעצמו", "וטווה", "על", "יריכו", "תכלת", "לציציתו", "ולאחרים", "בטובה", "דברי", "רבי", "מאיר", "ר'", "יהודה", "אומר", "מערים", "ומוכר", "את", "שלו", "וחוזר", "וכותב", "לעצמו", "ר'", "יוסי", "אומר", "כותב", "ומוכר", "כדרכו", "כדי", "פרנסתו"]
def paragraph3 : List String := ["אורי", "ליה", "רב", "לרב", "חננאל", "ואמרי", "לה", "רבה", "בר", "בר", "חנה", "לרב", "חננאל", "הלכה", "כותב", "ומוכר", "כדרכו", "כדי", "פרנסתו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayWrite (position : Nat) (forSale : Bool) := position == 3 || !forSale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 1 = ["יוסי"]) else
  if p = «rav» then decide ((words.drop 37).take 2 = ["רב", "לרב"]) else
  if p = «rav-chananel» then decide ((words.drop 39).take 1 = ["חננאל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 42).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 3 = ["דברי", "רבי", "מאיר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 48).take 6 = ["הלכה", "כותב", "ומוכר", "כדרכו", "כדי", "פרנסתו:"]) ∧
    (mayWrite 3 s = true ∧ mayWrite 1 true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WritingTefillinOnTheFestivalWeek
