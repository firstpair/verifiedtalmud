import VerifiedTalmud.Catalog
/-! 4a:5–7. The flag says they took part in the miracle. Rabbi Yehoshua ben Levi obligates women because they too were part of that miracle. The flags say Purim falls on Shabbat and that one decrees for Rabba’s concern. One might have decreed against expounding because of Rabba’s concern; he teaches that one expounds. -/
namespace Talmud.WomenReadTheMegillaPurimOnShabbat
open Catalog

def paragraph5 : List String := ["ואריב\"ל", "נשים", "חייבות", "במקרא", "מגילה", "שאף", "הן", "היו", "באותו", "הנס", "ואמר", "רבי", "יהושע", "בן", "לוי", "פורים", "שחל", "להיות", "בשבת", "שואלין", "ודורשין", "בענינו", "של", "יום"]
def paragraph6 : List String := ["מאי", "אריא", "פורים", "אפילו", "י\"ט", "נמי", "דתניא", "משה", "תיקן", "להם", "לישראל", "שיהו", "שואלין", "ודורשין", "בענינו", "של", "יום", "הלכות", "פסח", "בפסח", "הלכות", "עצרת", "בעצרת", "והלכות", "חג", "בחג"]
def paragraph7 : List String := ["פורים", "איצטריכא", "ליה", "מהו", "דתימא", "נגזור", "משום", "דרבה", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev ruling (p : Person) (partOfMiracle : Bool) : Bool := decide (p = «rabbi-yehoshua-b-levi») && partOfMiracle
abbrev expound (purimOnShabbat decreeLikeRabba : Bool) : Bool := !decreeLikeRabba
abbrev concernFrom : Person := «rabbah-b-nachmani»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 5 = ["ואמר", "רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 56).take 2 = ["משום", "דרבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 9 = ["נשים", "חייבות", "במקרא", "מגילה", "שאף", "הן", "היו", "באותו", "הנס"]) ∧
    (ruling «rabbi-yehoshua-b-levi» true = true ∧ ruling «rabbi-yehoshua-b-levi» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 55).take 3 = ["נגזור", "משום", "דרבה"]) ∧
    (concernFrom = «rabbah-b-nachmani» ∧ expound true false = true ∧ expound true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenReadTheMegillaPurimOnShabbat
