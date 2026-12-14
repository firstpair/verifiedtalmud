import VerifiedTalmud.Catalog
/-! 10b:14–16. The first flag says witnesses saw the bill delivered, the second that the bill is forged in its body. Rabbi Zeira says Rabbi Shimon follows Rabbi Elazar, for whom the witnesses of delivery effect the divorce, so the signatures do not matter. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai; Rabbi Elazar is left unnamed because the catalog has several Tannaim of that name. Rabbi Abba reports that Rabbi Elazar concedes that a bill forged in its body is invalid even with delivery witnesses; the Gemara then explains what case Rabbi Shimon addresses. -/
namespace Talmud.GentileCourtBillsAndDeliveryWitnesses
open Catalog

def paragraph14 : List String := ["רבי", "שמעון", "אומר", "אף", "אלו", "כשירין", "וכו':", "והא", "לאו", "בני", "כריתות", "נינהו"]
def paragraph15 : List String := ["אמר", "רבי", "זירא", "ירד", "ר'", "שמעון", "לשיטתו", "של", "רבי", "אלעזר", "דאמר", "עדי", "מסירה", "כרתי"]
def paragraph16 : List String := ["והאמר", "ר'", "אבא", "מודה", "ר'", "אלעזר", "במזויף", "מתוכו", "שפסול", "הכא", "במאי", "עסקינן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev validGet (deliveryWitnesses forgedInside : Bool) : Bool := deliveryWitnesses && !forgedInside

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "אומר", "אף"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 4 = ["אמר", "רבי", "זירא", "ירד"]) else
  if p = «rabbi-abba» then decide ((words.drop 27).take 3 = ["ר'", "אבא", "מודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 23).take 3 = ["עדי", "מסירה", "כרתי"]) ∧
    (validGet true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 29).take 6 = ["מודה", "ר'", "אלעזר", "במזויף", "מתוכו", "שפסול"]) ∧
    (validGet d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GentileCourtBillsAndDeliveryWitnesses
