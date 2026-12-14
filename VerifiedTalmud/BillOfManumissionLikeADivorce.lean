import VerifiedTalmud.Catalog
/-! 23a:14–15. There are three disputing views: Rabbi Meir, the Rabbis, and Rabbi Shimon ben Elazar, who allows a bill only through others. Rabba: “lah” is learned from the divorce; as a bill of divorce must leave the husband’s domain, a bill of manumission must leave the master’s, and a slave’s own hand is still the master’s. The flags mark receipt by another and leaving the master’s domain. -/
namespace Talmud.BillOfManumissionLikeADivorce
open Catalog

def paragraph14 : List String := ["אלא", "בכסף", "בין", "ע\"י", "אחרים", "בין", "ע\"י", "עצמו", "בשטר", "ע\"י", "אחרים", "ולא", "ע\"י", "עצמו", "ור\"ש", "בן", "אלעזר", "הוא", "דתניא", "ר'", "שמעון", "בן", "אלעזר", "אומר", "אף", "בשטר", "על", "ידי", "אחרים", "ולא", "ע\"י", "עצמו", "ושלש", "מחלוקות", "בדבר"]
def paragraph15 : List String := ["אמר", "רבה", "מ\"ט", "דר'", "שמעון", "בן", "אלעזר", "גמר", "לה", "לה", "מאשה", "מה", "אשה", "עד", "שיוציא", "גט", "לרשות", "שאינה", "שלו", "אף", "עבד", "נמי", "עד", "שיוציא", "גט", "לרשות", "שאינה", "שלו"]

def words : List String := paragraph14 ++ paragraph15
abbrev opinions (meir rabbis shimonBenElazar : Nat) : Nat := meir + rabbis + shimonBenElazar
abbrev effective (receivedByOther leavesHisDomain : Bool) := receivedByOther && leavesHisDomain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 19).take 5 = ["ר'", "שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 35).take 3 = ["אמר", "רבה", "מ\"ט"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 3 = ["ושלש", "מחלוקות", "בדבר"]) ∧
    (opinions 1 1 1 = 3 ∧ opinions a b c = c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold opinions
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 48).take 6 = ["עד", "שיוציא", "גט", "לרשות", "שאינה", "שלו"]) ∧
    (effective r true = r ∧ effective r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BillOfManumissionLikeADivorce
