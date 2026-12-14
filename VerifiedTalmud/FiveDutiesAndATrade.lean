import VerifiedTalmud.Catalog
/-! 29a:9–10. The flags mark a man and a mitzva owed to a son. Rav Yehuda reads the mishna as: men are obligated in them and women exempt. Five in the first list: circumcise, redeem, teach Torah, marry off and teach a trade; some add a sixth, teaching him to swim. Rabbi Yehuda says one who teaches no trade as good as teaches banditry. -/
namespace Talmud.FiveDutiesAndATrade
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יהודה", "ה\"ק", "כל", "מצות", "הבן", "המוטלות", "על", "האב", "לעשות", "לבנו", "אנשים", "חייבין", "ונשים", "פטורות"]
def paragraph10 : List String := ["תנינא", "להא", "דת\"ר", "האב", "חייב", "בבנו", "למולו", "ולפדותו", "וללמדו", "תורה", "ולהשיאו", "אשה", "וללמדו", "אומנות", "וי\"א", "אף", "להשיטו", "במים", "רבי", "יהודה", "אומר", "כל", "שאינו", "מלמד", "את", "בנו", "אומנות", "מלמדו", "ליסטות", "ליסטות", "ס\"ד", "אלא", "כאילו", "מלמדו", "ליסטות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev bound (man sonsMitzva : Bool) := man && sonsMitzva
abbrev duties (circumcise redeem torah marry trade swim : Nat) : Nat := circumcise + redeem + torah + marry + trade + swim

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["המוטלות", "על", "האב", "לעשות", "לבנו"]) ∧
    (bound true true = true ∧ bound false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["למולו", "ולפדותו", "וללמדו", "תורה", "ולהשיאו", "אשה"]) ∧
    (duties 1 1 1 1 1 0 = 5 ∧ duties 1 1 1 1 1 n = 5 + n) := by
  refine ⟨by decide, ?_⟩
  unfold duties
  omega

end Talmud.FiveDutiesAndATrade
