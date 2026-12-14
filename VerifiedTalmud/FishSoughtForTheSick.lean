import VerifiedTalmud.Catalog
/-! 98a:5. The first flag says fish is sought for an invalid; the second that it is found. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The prophecy first makes the waters sink so that fish are not found, and then says the horn of Israel will sprout on that day. If fish are found, the sign is not fulfilled. -/
namespace Talmud.FishSoughtForTheSick
open Catalog

def words : List String := ["אמר", "רבי", "חנינא", "אין", "בן", "דוד", "בא", "עד", "שיתבקש", "דג", "לחולה", "ולא", "ימצא", "שנאמר", "(יחזקאל", "לב,", "יד)", "אז", "אשקיע", "מימיהם", "ונהרותם", "כשמן", "אוליך", "וכתב", "(בתריה)", "(יחזקאל", "כט,", "כא)", "ביום", "ההוא", "אצמיח", "קרן", "לבית", "ישראל"]

abbrev signFulfilled (fishSought fishFound : Bool) := fishSought && !fishFound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "חנינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 10 = ["אין", "בן", "דוד", "בא", "עד", "שיתבקש", "דג", "לחולה", "ולא", "ימצא"]) ∧
    (signFulfilled true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 28).take 6 = ["ביום", "ההוא", "אצמיח", "קרן", "לבית", "ישראל"]) ∧
    (signFulfilled s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FishSoughtForTheSick
